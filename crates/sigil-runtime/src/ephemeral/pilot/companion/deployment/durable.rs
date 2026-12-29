//! One active operator per tool across processes on a trusted local host.
//! The anchor stays outside the rollback domain of the deployment ledger.
mod approval;
pub(super) use approval::Approval;
pub use approval::{SignedController, SignedEndpoint, SignedReload};

use super::super::Policy;
use super::{
    Candidate, CertificateJson, Controller, Endpoint, Failure, IoGrants, Reload, Result,
    ToolResult, Worker,
};
use sha2::{Digest, Sha256};
use std::{
    fs::{File, Metadata, TryLockError, symlink_metadata},
    os::unix::fs::{FileExt, MetadataExt, OpenOptionsExt},
    path::{Path, PathBuf},
    process,
    sync::{
        Arc, Weak,
        atomic::{AtomicBool, Ordering},
    },
};

type Domain = [u8; 32];
const ANCHOR: u8 = 1;
const LEDGER: u8 = 2;
const SIGNED_ANCHOR: u8 = 3;
const SIGNED_LEDGER: u8 = 4;
const SIZE: usize = 81;

fn record(role: u8, domain: Domain, generation: u64) -> [u8; SIZE] {
    let mut bytes = [0; SIZE];
    bytes[..8].copy_from_slice(b"SIGIL-G\x01");
    bytes[8] = role;
    bytes[9..41].copy_from_slice(&domain);
    bytes[41..49].copy_from_slice(&generation.to_be_bytes());
    let check = Sha256::digest(&bytes[..49]);
    bytes[49..].copy_from_slice(&check);
    bytes
}

fn storage<T>(r: std::io::Result<T>) -> Result<T> {
    r.map_err(|_| Failure::Persistence)
}

fn private(meta: &Metadata, mode: u32) -> bool {
    meta.uid() == rustix::process::geteuid().as_raw() && meta.mode() & 0o7777 == mode
}

fn identity(m: &Metadata) -> (u64, u64) {
    (m.dev(), m.ino())
}

fn parent(path: &Path) -> Result<(&Path, Metadata)> {
    let dir = path.parent().ok_or(Failure::Persistence)?;
    let meta = storage(symlink_metadata(dir))?;
    if !path.is_absolute() || path.file_name().is_none() || !meta.is_dir() || !private(&meta, 0o700)
    {
        return Err(Failure::Persistence);
    }
    Ok((dir, meta))
}

struct Locked {
    path: PathBuf,
    directory: (u64, u64),
    file: File,
    role: u8,
}

impl Locked {
    fn acquire(path: &Path, role: u8, create: bool) -> Result<Self> {
        let (_, dir) = parent(path)?;
        let file = storage(
            File::options()
                .read(true)
                .write(true)
                .create_new(create)
                .mode(0o600)
                .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
                .open(path),
        )?;
        file.try_lock().map_err(|e| match e {
            TryLockError::WouldBlock => Failure::Busy,
            _ => Failure::Persistence,
        })?;
        let held = Self {
            path: path.into(),
            directory: identity(&dir),
            file,
            role,
        };
        held.validate(if create { 0 } else { SIZE as u64 })?;
        Ok(held)
    }

    fn validate(&self, len: u64) -> Result<()> {
        let actual = storage(self.file.metadata())?;
        let named = storage(symlink_metadata(&self.path))?;
        if !actual.is_file()
            || actual.nlink() != 1
            || !private(&actual, 0o600)
            || actual.len() != len
            || identity(&actual) != identity(&named)
            || identity(&parent(&self.path)?.1) != self.directory
        {
            return Err(Failure::Persistence);
        }
        Ok(())
    }

    fn read(&self, domain: Domain) -> Result<u64> {
        self.validate(SIZE as u64)?;
        let mut buf = [0; SIZE];
        storage(self.file.read_exact_at(&mut buf, 0))?;
        let generation =
            u64::from_be_bytes(buf[41..49].try_into().map_err(|_| Failure::Persistence)?);
        if buf != record(self.role, domain, generation) {
            return Err(Failure::Persistence);
        }
        Ok(generation)
    }

    fn write(&self, domain: Domain, generation: u64) -> Result<()> {
        // Keep the locked inode stable. A torn write or disagreement is a
        // hard failure on reopen. Never select the older of two records.
        storage(
            self.file
                .write_all_at(&record(self.role, domain, generation), 0),
        )?;
        storage(self.file.sync_all())?;
        if self.read(domain)? != generation {
            return Err(Failure::Persistence);
        }
        Ok(())
    }

    fn sync_parent(&self) -> Result<()> {
        let (dir, _) = parent(&self.path)?;
        let handle = storage(File::open(dir))?;
        storage(handle.sync_all())
    }
}

struct Lease {
    anchor: Locked,
    ledger: Locked,
    domain: Domain,
    pid: u32,
    failed: AtomicBool,
}

impl Lease {
    fn acquire(
        ledger: &Path,
        anchor: &Path,
        domain: Domain,
        create: bool,
        signed: bool,
    ) -> Result<Self> {
        if domain == [0; 32] || identity(&parent(ledger)?.1) == identity(&parent(anchor)?.1) {
            return Err(Failure::Persistence);
        }
        Ok(Self {
            anchor: Locked::acquire(anchor, if signed { SIGNED_ANCHOR } else { ANCHOR }, create)?,
            ledger: Locked::acquire(ledger, if signed { SIGNED_LEDGER } else { LEDGER }, create)?,
            domain,
            pid: process::id(),
            failed: AtomicBool::new(false),
        })
    }

    fn check(&self, generation: u64) -> Result<()> {
        if self.failed.load(Ordering::SeqCst)
            || self.pid != process::id()
            || self.anchor.read(self.domain) != Ok(generation)
            || self.ledger.read(self.domain) != Ok(generation)
        {
            self.failed.store(true, Ordering::SeqCst);
        }
        if self.failed.load(Ordering::SeqCst) {
            return Err(Failure::Persistence);
        }
        Ok(())
    }

    // Only called after withdrawal drains all prior readers. Latch closed
    // before the first write, including on cancellation or a failed sync.
    fn advance(&self, last: u64, next: u64) -> Result<()> {
        self.check(last)?;
        self.failed.store(true, Ordering::SeqCst);
        self.anchor.write(self.domain, next)?;
        self.ledger.write(self.domain, next)?;
        self.failed.store(false, Ordering::SeqCst);
        self.check(next)
    }
}

/// Operator-only. Both private directories and their ancestors must be
/// stable and operator-controlled. Keep the independent floor and the
/// mapping from the tool to its paths and domain outside requests.
pub struct DurableController {
    // Drop order matters. Close and drain before releasing the file locks.
    owner: Controller,
    lease: Arc<Lease>,
}

#[must_use]
pub struct DurableReload<'a> {
    pending: Reload<'a>,
    lease: &'a Arc<Lease>,
}

#[derive(Clone)]
pub struct DurableEndpoint {
    endpoint: Endpoint,
    lease: Weak<Lease>,
    generation: u64,
}

impl DurableController {
    /// One-time provisioning for a new tool only. Never call as recovery.
    /// Neither path may exist. Keep the anchor separate from tool backups.
    pub fn provision(ledger: &Path, anchor: &Path, domain: [u8; 32]) -> Result<()> {
        Self::provision_mode(ledger, anchor, domain, false)
    }

    fn provision_mode(ledger: &Path, anchor: &Path, domain: Domain, signed: bool) -> Result<()> {
        let lease = Lease::acquire(ledger, anchor, domain, true, signed)?;
        for copy in [&lease.anchor, &lease.ledger] {
            copy.write(domain, 0)?;
            copy.sync_parent()?;
        }
        lease.check(0)
    }

    /// Open offline. Require both copies and an externally trusted floor.
    /// A discrepancy requires operator reconciliation before reopening.
    pub fn open(ledger: &Path, anchor: &Path, domain: [u8; 32], minimum: u64) -> Result<Self> {
        Self::open_mode(ledger, anchor, domain, minimum, false)
    }

    fn open_mode(
        ledger: &Path,
        anchor: &Path,
        domain: Domain,
        minimum: u64,
        signed: bool,
    ) -> Result<Self> {
        let lease = Lease::acquire(ledger, anchor, domain, false, signed)?;
        let last = lease.anchor.read(domain)?;
        lease.check(last)?;
        if last < minimum {
            return Err(Failure::Generation);
        }
        Ok(Self {
            owner: Controller::new(last),
            lease: Arc::new(lease),
        })
    }

    /// Begin before loading a replacement. A failed or abandoned install
    /// cannot free its generation, even if the process exits.
    pub fn begin(&mut self, next: u64) -> Result<DurableReload<'_>> {
        let last = self.owner.last;
        let pending = self.owner.begin(next)?;
        self.lease.advance(last, next)?;
        Ok(DurableReload {
            pending,
            lease: &self.lease,
        })
    }

    pub fn withdraw(&mut self) {
        self.owner.withdraw();
    }
}

impl DurableReload<'_> {
    /// This reservation can publish only an isolated deployment.
    pub fn install_isolated(
        self,
        worker: &Worker,
        policy: Policy,
        chosen: Candidate<'_>,
        record: &[u8],
        supplied: CertificateJson,
    ) -> Result<DurableEndpoint> {
        self.install(worker, policy, chosen, record, supplied, None)
    }

    fn install(
        self,
        worker: &Worker,
        policy: Policy,
        chosen: Candidate<'_>,
        record: &[u8],
        supplied: CertificateJson,
        approval: Option<Box<Approval>>,
    ) -> Result<DurableEndpoint> {
        if (self.lease.anchor.role == SIGNED_ANCHOR) != approval.is_some() {
            return Err(Failure::Approval);
        }
        let generation = self.pending.0.last;
        let endpoint = self.pending.install_checked(
            worker,
            policy,
            chosen,
            record,
            supplied,
            super::isolated::Checks {
                current: &|| self.lease.check(generation),
                approval,
            },
        )?;
        Ok(DurableEndpoint {
            endpoint,
            lease: Arc::downgrade(self.lease),
            generation,
        })
    }
}

impl DurableEndpoint {
    /// Hold the reader through the final durable-state check. A stale
    /// handle cannot check or poison a newer generation.
    pub fn execute(
        &self,
        candidate: Candidate<'_>,
        public_input: &[u8],
        budget: u64,
        grants: &IoGrants,
    ) -> Result<ToolResult> {
        self.endpoint.with_current(|live| {
            let lease = self.lease.upgrade().ok_or(Failure::Retired)?;
            let super::Execution::Isolated(tool) = &live.execution else {
                return Err(Failure::Worker);
            };
            tool.run(
                candidate,
                public_input,
                budget,
                grants,
                &live.certificate,
                || lease.check(self.generation),
            )
        })
    }
}
