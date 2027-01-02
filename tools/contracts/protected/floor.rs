//! A rollback witness with no restorable signing state. One supervised
//! process owns one domain. The operator approves its ephemeral public key.
//! Loss of that process ends the domain, including all earlier approvals.
use crate::{
    Config, Failure, Result, digest, hash, hex,
    state::{Record, private_dir},
};
use ring::signature::{ED25519, UnparsedPublicKey};
use std::{
    os::unix::net::UnixDatagram,
    path::{Path, PathBuf},
    time::Duration,
};

const APPROVE: &[u8] = b"SIGIL-PROTECTED-SCAN\x02";
const RECEIPT: &[u8] = b"SIGIL-FLOOR-REPLY\x01";
const CHECK: u8 = 0;
const ADVANCE: u8 = 1;
const QUARANTINE: u8 = 2;
// operation, domain, random challenge, predecessor, successor, approval
const FRAME: usize = 1 + 32 + 32 + 41 + 41 + 64;

pub(crate) fn domain(operator: &[u8; 32], key: &[u8; 32]) -> [u8; 32] {
    hash(&[b"SIGIL-FLOOR-DOMAIN\x01".as_slice(), operator, key].concat())
}

pub(crate) fn approval(
    domain: &[u8; 32],
    key: &[u8; 32],
    minimum: u64,
    generation: u64,
    statement: &[u8; 32],
) -> Vec<u8> {
    [
        APPROVE,
        domain,
        key,
        &minimum.to_be_bytes(),
        &generation.to_be_bytes(),
        statement,
    ]
    .concat()
}

fn wire(record: Record) -> [u8; 41] {
    let mut bytes = [0; 41];
    bytes[..8].copy_from_slice(&record.generation.to_be_bytes());
    bytes[8..40].copy_from_slice(&record.statement);
    bytes[40] = u8::from(record.quarantined);
    bytes
}

fn directory(path: &Path) -> Result<&Path> {
    let dir = path.parent().ok_or(Failure::Persistence)?;
    private_dir(dir)?;
    // Keep both the service and random client names below Darwin sun_path.
    if dir.as_os_str().as_encoded_bytes().len() > 72 || path.file_name() != Some("floor".as_ref()) {
        return Err(Failure::Persistence);
    }
    Ok(dir)
}

struct Socket(PathBuf);
impl Drop for Socket {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

pub(crate) struct Witness {
    path: PathBuf,
    key: [u8; 32],
    domain: [u8; 32],
    signature: [u8; 64],
}

impl Witness {
    pub(crate) fn new(cfg: &Config, signature: Option<&[u8]>) -> Result<Self> {
        directory(&cfg.floor)?;
        Ok(Self {
            path: cfg.floor.clone(),
            key: digest(&cfg.floor_key)?,
            domain: digest(&cfg.domain)?,
            signature: match signature {
                Some(s) => s.try_into().map_err(|_| Failure::Approval)?,
                None => [0; 64],
            },
        })
    }
    // A single datagram in each direction, no queue wait, bounded read,
    // no cached answers. An ambiguous advance can only strand a deployment.
    pub(crate) fn confirm(&self, current: Record, next: Record) -> Result<()> {
        let dir = directory(&self.path)?;
        let mut challenge = [0; 32];
        getrandom::getrandom(&mut challenge).map_err(|_| Failure::Persistence)?;
        let mut frame = [0u8; FRAME];
        frame[0] = if current == next {
            CHECK
        } else if next.quarantined {
            QUARANTINE
        } else {
            ADVANCE
        };
        frame[1..33].copy_from_slice(&self.domain);
        frame[33..65].copy_from_slice(&challenge);
        frame[65..106].copy_from_slice(&wire(current));
        frame[106..147].copy_from_slice(&wire(next));
        if current != next {
            frame[147..].copy_from_slice(&self.signature);
        }
        let exchange = || -> std::io::Result<()> {
            let client = dir.join(hex(&challenge[..12]));
            let socket = UnixDatagram::bind(&client)?;
            let _cleanup = Socket(client);
            socket.set_nonblocking(true)?;
            if socket.send_to(&frame, &self.path)? != FRAME {
                return Err(std::io::ErrorKind::WriteZero.into());
            }
            socket.set_nonblocking(false)?;
            socket.set_read_timeout(Some(Duration::from_millis(500)))?;
            let mut sig = [0; 65];
            let (n, addr) = socket.recv_from(&mut sig)?;
            if n != 64
                || addr.as_pathname() != Some(&self.path)
                || UnparsedPublicKey::new(&ED25519, self.key)
                    .verify(&[RECEIPT, &frame].concat(), &sig[..64])
                    .is_err()
            {
                return Err(std::io::ErrorKind::InvalidData.into());
            }
            Ok(())
        };
        exchange().map_err(|_| Failure::Persistence)
    }
}

#[cfg(sigil_protected_floor)]
pub(crate) mod service {
    use super::*;
    use ring::{
        rand::SystemRandom,
        signature::{Ed25519KeyPair, KeyPair},
    };
    use rustix::process::{Resource, Rlimit, setrlimit};
    use std::io::Write;

    fn serve() -> Result<()> {
        let mut args = std::env::args_os().skip(1);
        let path = PathBuf::from(args.next().ok_or(Failure::Policy)?);
        let operator = digest(
            args.next()
                .and_then(|k| k.into_string().ok())
                .as_deref()
                .ok_or(Failure::Policy)?,
        )?;
        if args.next().is_some() {
            return Err(Failure::Policy);
        }
        let dir = directory(&path)?;
        setrlimit(
            Resource::Core,
            Rlimit {
                current: Some(0),
                maximum: Some(0),
            },
        )
        .map_err(|_| Failure::Persistence)?;
        let pkcs8 = Ed25519KeyPair::generate_pkcs8(&SystemRandom::new())
            .map_err(|_| Failure::Persistence)?;
        let signing =
            Ed25519KeyPair::from_pkcs8(pkcs8.as_ref()).map_err(|_| Failure::Persistence)?;
        let key: [u8; 32] = signing
            .public_key()
            .as_ref()
            .try_into()
            .map_err(|_| Failure::Persistence)?;
        let id = domain(&operator, &key);
        let socket = UnixDatagram::bind(&path).map_err(|_| Failure::Persistence)?;
        let _cleanup = Socket(path.clone());
        socket
            .set_write_timeout(Some(Duration::from_millis(100)))
            .map_err(|_| Failure::Persistence)?;
        let mut out = std::io::stdout().lock();
        writeln!(out, "{} {}", hex(&key), hex(&id))
            .and_then(|()| out.flush())
            .map_err(|_| Failure::Persistence)?;
        drop(out);
        let mut current = Record::BLANK;
        let mut last = [0; 64];
        loop {
            let mut raw = [0; FRAME + 1];
            let (n, addr) = socket
                .recv_from(&mut raw)
                .map_err(|_| Failure::Persistence)?;
            let Some(peer) = addr.as_pathname() else {
                continue;
            };
            if n != FRAME
                || peer.parent() != Some(dir)
                || peer == path
                || raw[1..33] != id
                || raw[65..106] != wire(current)
            {
                continue;
            }
            let mut generation = [0; 8];
            generation.copy_from_slice(&raw[106..114]);
            let mut next = Record {
                generation: u64::from_be_bytes(generation),
                statement: [0; 32],
                quarantined: raw[146] != 0,
            };
            next.statement.copy_from_slice(&raw[114..146]);
            let sig = &raw[147..FRAME];
            match raw[0] {
                CHECK if next == current && sig == [0; 64] => {}
                ADVANCE
                    if next.generation > current.generation
                        && !next.quarantined
                        && UnparsedPublicKey::new(&ED25519, operator)
                            .verify(
                                &approval(
                                    &id,
                                    &key,
                                    current.generation,
                                    next.generation,
                                    &next.statement,
                                ),
                                sig,
                            )
                            .is_ok() =>
                {
                    last.copy_from_slice(sig);
                }
                QUARANTINE
                    if current.generation > 0
                        && !current.quarantined
                        && sig == last
                        && next
                            == (Record {
                                quarantined: true,
                                ..current
                            }) => {}
                _ => continue,
            }
            // Consume before acknowledging, even when the caller disappears.
            current = next;
            let sig = signing.sign(&[RECEIPT, &raw[..FRAME]].concat());
            let _ = socket.send_to(sig.as_ref(), peer);
        }
    }

    pub(crate) fn run() {
        if serve().is_err() {
            std::process::exit(1);
        }
    }
}
