//! Operator-controlled review for the Public, grantless modeled-Wasm pilot.
//!
//! A review is local to a trusted caller. The caller controls the post-patch
//! source, policy generation, and Public classification. Use Controller for
//! reloads. Companion bytes are inert and cannot recreate a review.
//! The compiled proof materials require independent, trusted build replay.
//! This experiment confers no production claim or certificate status.

use super::{
    Artifact, Contract, Failure, IoGrants, MAX_INPUT, Observation, Result, ToolResult,
    checked_image, ephemeral_host_profile, invoke,
};
use sha2::{Digest, Sha256};
use sigil_compiler::{CompilerContext, functional::observe, package::compiler_identity_hash};
use std::sync::LazyLock;

mod deployment;
#[cfg(any(target_os = "linux", target_os = "macos"))]
pub mod required;
pub use deployment::{Controller, Endpoint, Reload};
#[cfg(any(target_os = "linux", target_os = "macos"))]
pub use deployment::{
    DurableController, DurableEndpoint, DurableReload, MemoryBound, SignedController,
    SignedEndpoint, SignedReload, Worker, worker_request,
};

type Hash = [u8; 32];
type Files = &'static [(&'static str, &'static [u8])];

macro_rules! sources {
    ($($path:literal),+ $(,)?) => {
        &[$(($path, include_bytes!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../", $path)))),+]
    };
}

#[path = "materials.rs"]
mod materials;
use materials::*;

const MAGIC: &[u8; 10] = b"SIGIL-FCP\x01";
const SIZE: usize = MAGIC.len() + 1 + 8 + 2 + 8 + 5 * 32;
const MAX_NAME_BYTES: usize = 1024;

fn tree(domain: &[u8], files: Files) -> Hash {
    let mut h = Sha256::new();
    h.update(domain);
    for (path, bytes) in files {
        h.update((path.len() as u32).to_be_bytes());
        h.update(path.as_bytes());
        h.update(Sha256::digest(bytes));
    }
    h.finalize().into()
}

// Only immutable build data is memoized. A source, decision, companion,
// policy, guest input or grant can never enter this cache.
static BUILD: LazyLock<[Hash; 3]> = LazyLock::new(|| {
    let mut compiler = Sha256::new();
    compiler.update(b"SIGIL-FCP/compiler/v1\0default-options\0");
    compiler.update(compiler_identity_hash().as_bytes());
    let mut runtime = Sha256::new();
    runtime.update(b"SIGIL-FCP/runtime/v1\0");
    runtime.update([
        u8::from(cfg!(feature = "trace")),
        u8::from(cfg!(feature = "ddc")),
    ]);
    runtime.update(tree(b"SIGIL-FCP/host/v1\0", HOST_FILES));
    [
        compiler.finalize().into(),
        runtime.finalize().into(),
        tree(b"SIGIL-FCP/proof/v1\0", PROOF_FILES),
    ]
});

/// Version 1 fixes the endpoint, assumptions, profile, empty grants and
/// completion rule. An operator needing different terms cannot use this API.
#[derive(Clone, Copy)]
pub struct Policy {
    pub contract: Contract,
    pub generation: u64,
    pub max_public_bytes: u16,
    pub max_budget: u64,
}

impl Policy {
    fn sufficient(self, len: usize) -> u64 {
        match self.contract {
            Contract::Echo => 0,
            Contract::FirstLine => len as u64 + 1,
        }
    }

    fn check(self) -> Result<()> {
        let max = usize::from(self.max_public_bytes);
        if self.generation == 0 || max > MAX_INPUT || self.max_budget < self.sufficient(max) {
            return Err(Failure::Policy);
        }
        if !cfg!(any(
            all(target_arch = "aarch64", target_os = "macos"),
            all(
                target_arch = "x86_64",
                target_os = "linux",
                target_env = "gnu",
                target_pointer_width = "64"
            ),
        )) {
            return Err(Failure::HostProfile);
        }
        Ok(())
    }

    fn companion(self, record: &[u8]) -> Result<[u8; SIZE]> {
        let [compiler, runtime, proof] = *BUILD;
        if proof != EXPECTED_PROOF {
            return Err(Failure::Proof);
        }
        let mut buf = [0; SIZE];
        let mut tail = buf.as_mut_slice();
        let mut push = |part: &[u8]| {
            let (head, rest) = std::mem::take(&mut tail).split_at_mut(part.len());
            head.copy_from_slice(part);
            tail = rest;
        };
        push(MAGIC);
        push(&[match self.contract {
            Contract::Echo => 1,
            Contract::FirstLine => 2,
        }]);
        push(&self.generation.to_be_bytes());
        push(&self.max_public_bytes.to_be_bytes());
        push(&self.max_budget.to_be_bytes());
        push(&Sha256::digest(record));
        push(&compiler);
        push(&runtime);
        push(&proof);
        push(&KERNEL_EVIDENCE);
        assert!(tail.is_empty());
        Ok(buf)
    }

    fn check_call(
        self,
        expected: Candidate<'_>,
        actual: Candidate<'_>,
        length: usize,
        budget: u64,
    ) -> Result<()> {
        if length > usize::from(self.max_public_bytes)
            || budget > self.max_budget
            || budget < self.sufficient(length)
        {
            return Err(Failure::Policy);
        }
        if actual.companion != expected.companion {
            return Err(Failure::Companion);
        }
        if actual.name != expected.name || actual.source != expected.source {
            return Err(Failure::Subject);
        }
        Ok(())
    }

    fn fresh(
        self,
        frozen: Candidate<'_>,
        bytes: &[u8],
    ) -> Result<(Contract, Observation, Artifact)> {
        let host = CompilerContext::with_host_profile(ephemeral_host_profile());
        let fresh = observe(frozen.name, frozen.source, &host).map_err(|_| Failure::Subject)?;
        let record = fresh.replay(bytes).map_err(Failure::Capture)?;
        if self.companion(record.bytes())? != frozen.companion {
            return Err(Failure::Companion);
        }
        Ok((self.contract, fresh, record))
    }
}

/// These three untrusted byte sequences are compared, never interpreted.
/// The declared source is the entire one-file graph after patching.
#[derive(Clone, Copy)]
pub struct Candidate<'a> {
    pub name: &'a str,
    pub source: &'a str,
    pub companion: &'a [u8],
}

/// Retain the full record in memory to compare every byte in addition to
/// checking digests. Neither the review nor the candidate implements Debug.
pub struct Review {
    policy: Policy,
    name: String,
    source: String,
    record: Artifact,
    companion: [u8; SIZE],
}

impl Review {
    /// Operator step. Inspect a trusted choice of program, independently of
    /// any candidate. This is the only constructor.
    pub fn new(policy: Policy, chosen: Observation) -> Result<Self> {
        policy.check()?;
        let name = &chosen.compilation().source_name;
        if name.is_empty() || name.len() > MAX_NAME_BYTES || name.contains('\0') {
            return Err(Failure::Subject);
        }
        let host = CompilerContext::with_host_profile(ephemeral_host_profile());
        let (fresh, record) = chosen.reverify(&host).map_err(Failure::Capture)?;
        checked_image(policy.contract, &fresh, &record)?;
        Ok(Self {
            policy,
            name: fresh.compilation().source_name.clone(),
            source: fresh.source().to_owned(),
            companion: policy.companion(record.bytes())?,
            record,
        })
    }

    /// Fixed-size comparison data for a Public program. Treat it as
    /// sensitive if the source or review itself is confidential.
    pub fn companion(&self) -> &[u8] {
        &self.companion
    }

    /// Request step. Use only the operator's frozen inputs for compilation.
    /// The result is an ordinary tool result without an execution label.
    pub fn execute(
        &self,
        candidate: Candidate<'_>,
        public_input: &[u8],
        budget: u64,
        grants: &IoGrants,
    ) -> Result<ToolResult> {
        invoke(public_input, budget, grants, || {
            self.resolve(candidate, public_input.len(), budget)
        })
    }

    fn resolve(
        &self,
        candidate: Candidate<'_>,
        length: usize,
        budget: u64,
    ) -> Result<(Contract, Observation, Artifact)> {
        self.policy
            .check_call(self.frozen(), candidate, length, budget)?;
        self.fresh()
    }

    fn frozen(&self) -> Candidate<'_> {
        Candidate {
            name: &self.name,
            source: &self.source,
            companion: &self.companion,
        }
    }

    fn fresh(&self) -> Result<(Contract, Observation, Artifact)> {
        self.policy.fresh(self.frozen(), self.record.bytes())
    }
}
