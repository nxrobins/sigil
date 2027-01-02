//! Two locked local records and a live, independent monotonic witness.
//! No repair or provisioning on open.
//! Retain the last generation, its signed descriptor digest and quarantine
//! bit, never input/output bytes. Both locked records must agree.
use crate::{Config, Failure, Result, hash};
use std::fs::{File, Metadata, TryLockError, symlink_metadata};
use std::os::unix::fs::{FileExt, MetadataExt, OpenOptionsExt};
use std::path::{Path, PathBuf};

fn storage<T>(r: std::io::Result<T>) -> Result<T> {
    r.map_err(|_| Failure::Persistence)
}

pub(crate) fn private_dir(p: &Path) -> Result<(u64, u64)> {
    let meta = storage(symlink_metadata(p))?;
    if !p.is_absolute() || !meta.is_dir() || !private(&meta, 0o700) {
        return Err(Failure::Persistence);
    }
    Ok((meta.dev(), meta.ino()))
}

fn private(m: &Metadata, mode: u32) -> bool {
    m.uid() == rustix::process::geteuid().as_raw() && m.mode() & 0o7777 == mode
}

pub(crate) fn read(p: &Path, limit: usize) -> Result<Vec<u8>> {
    use std::io::Read;
    let f = storage(
        File::options()
            .read(true)
            .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
            .open(p),
    )?;
    let m = storage(f.metadata())?;
    if !m.is_file()
        || m.nlink() != 1
        || !private(&m, 0o600)
        || m.len() == 0
        || m.len() > limit as u64
    {
        return Err(Failure::Persistence);
    }
    let mut buf = vec![];
    storage(f.take(limit as u64 + 1).read_to_end(&mut buf))?;
    if buf.len() as u64 != m.len() {
        return Err(Failure::Persistence);
    }
    Ok(buf)
}

const SIZE: usize = 8 + 1 + 32 + 8 + 32 + 1 + 32;

#[derive(PartialEq, Eq, Clone, Copy)]
pub(crate) struct Record {
    pub(crate) generation: u64,
    pub(crate) statement: [u8; 32],
    pub(crate) quarantined: bool,
}

impl Record {
    pub(crate) const BLANK: Self = Self {
        generation: 0,
        statement: [0; 32],
        quarantined: false,
    };
    fn encode(&self, role: u8, domain: [u8; 32]) -> Vec<u8> {
        let mut bytes = b"SIGIL-G\x01".to_vec();
        bytes.push(role);
        bytes.extend(domain);
        bytes.extend(self.generation.to_be_bytes());
        bytes.extend(self.statement);
        bytes.push(u8::from(self.quarantined));
        bytes.extend(hash(&bytes));
        bytes
    }
}

struct Locked {
    path: PathBuf,
    parent: (u64, u64),
    role: u8,
    file: File,
    domain: [u8; 32],
}

impl Locked {
    fn acquire(path: &Path, role: u8, domain: [u8; 32], create: bool) -> Result<Self> {
        let parent = private_dir(path.parent().ok_or(Failure::Persistence)?)?;
        let file = storage(
            File::options()
                .read(true)
                .write(true)
                .create_new(create)
                .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
                .mode(0o600)
                .open(path),
        )?;
        file.try_lock().map_err(|e| match e {
            TryLockError::WouldBlock => Failure::Busy,
            _ => Failure::Persistence,
        })?;
        let held = Self {
            path: path.to_owned(),
            parent,
            role,
            file,
            domain,
        };
        held.validate(if create { 0 } else { SIZE })?;
        Ok(held)
    }
    fn validate(&self, size: usize) -> Result<()> {
        let actual = storage(self.file.metadata())?;
        let named = storage(symlink_metadata(&self.path))?;
        if !actual.is_file()
            || actual.nlink() != 1
            || !private(&actual, 0o600)
            || actual.len() != size as u64
            || (actual.dev(), actual.ino()) != (named.dev(), named.ino())
            || self.parent != private_dir(self.path.parent().ok_or(Failure::Persistence)?)?
        {
            return Err(Failure::Persistence);
        }
        Ok(())
    }
    fn get(&self) -> Result<Record> {
        self.validate(SIZE)?;
        let mut buf = [0; SIZE];
        storage(self.file.read_exact_at(&mut buf, 0))?;
        let record = Record {
            generation: u64::from_be_bytes(
                buf[41..49].try_into().map_err(|_| Failure::Persistence)?,
            ),
            statement: buf[49..81].try_into().map_err(|_| Failure::Persistence)?,
            quarantined: buf[81] != 0,
        };
        if record.encode(self.role, self.domain) != buf {
            return Err(Failure::Persistence);
        }
        Ok(record)
    }
    fn put(&self, record: Record, provision: bool) -> Result<()> {
        storage(
            self.file
                .write_all_at(&record.encode(self.role, self.domain), 0),
        )?;
        storage(self.file.sync_all())?;
        if self.get()? != record {
            return Err(Failure::Persistence);
        }
        if provision {
            storage(
                storage(File::open(self.path.parent().ok_or(Failure::Persistence)?))?.sync_all(),
            )?;
        }
        Ok(())
    }
}

pub(crate) struct Lease {
    witness: crate::floor::Witness,
    copies: [Locked; 2],
    current: Record,
    pid: u32,
}
impl Lease {
    pub fn acquire(cfg: &Config, signature: Option<&[u8]>) -> Result<Self> {
        let witness = crate::floor::Witness::new(cfg, signature)?;
        let provision = signature.is_none();
        if provision {
            witness.confirm(Record::BLANK, Record::BLANK)?;
        }
        let domain = crate::digest(&cfg.domain)?;
        if private_dir(cfg.anchor.parent().ok_or(Failure::Persistence)?)?
            == private_dir(cfg.ledger.parent().ok_or(Failure::Persistence)?)?
        {
            return Err(Failure::Persistence);
        }
        let copies = [
            Locked::acquire(&cfg.anchor, 1, domain, provision)?,
            Locked::acquire(&cfg.ledger, 2, domain, provision)?,
        ];
        let current = if provision {
            let blank = Record::BLANK;
            for item in &copies {
                item.put(blank, true)?;
            }
            blank
        } else {
            copies[0].get()?
        };
        let lease = Self {
            witness,
            copies,
            current,
            pid: std::process::id(),
        };
        lease.check()?;
        if current.generation != cfg.minimum || cfg.generation <= current.generation {
            return Err(Failure::Generation);
        }
        Ok(lease)
    }
    pub fn check(&self) -> Result<()> {
        if self.pid != std::process::id()
            || self.copies[0].get()? != self.current
            || self.copies[1].get()? != self.current
        {
            return Err(Failure::Persistence);
        }
        self.witness.confirm(self.current, self.current)
    }
    fn update(&mut self, next: Record) -> Result<()> {
        self.check()?;
        self.witness.confirm(self.current, next)?;
        for file in &self.copies {
            file.put(next, false)?;
        }
        self.current = next;
        self.check()
    }
    pub fn install(&mut self, cfg: &Config, statement: [u8; 32]) -> Result<()> {
        if cfg.generation <= self.current.generation || self.current.generation != cfg.minimum {
            return Err(Failure::Generation);
        }
        self.update(Record {
            generation: cfg.generation,
            statement,
            quarantined: false,
        })
    }
    pub fn quarantine(&mut self) -> Result<()> {
        self.update(Record {
            quarantined: true,
            ..self.current
        })
    }
}
