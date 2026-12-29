//! A single, process-local deployment of a reviewed Public tool.
//!
//! Only the operator holds the controller. Request handlers receive weak
//! handles to one publication. Replacing it never retargets those handles.
//! The operator authenticates deployment inputs and persists the generation
//! across restarts. No certificate or file is loaded from a request.

use super::{
    Candidate, Failure, IoGrants, Observation, Result, Review, ToolResult, checked_image, invoke,
};
use sigil_compiler::certificate::{CERTIFICATE_SCHEMA_VERSION, CertificateJson};
use std::sync::{
    Arc, RwLock, Weak,
    atomic::{AtomicBool, Ordering},
};

#[cfg(any(target_os = "linux", target_os = "macos"))]
mod durable;
#[cfg(any(target_os = "linux", target_os = "macos"))]
mod isolated;
#[cfg(test)]
mod tests;
#[cfg(any(target_os = "linux", target_os = "macos"))]
pub use durable::{
    DurableController, DurableEndpoint, DurableReload, SignedController, SignedEndpoint,
    SignedReload,
};
#[cfg(any(target_os = "linux", target_os = "macos"))]
pub use isolated::{MemoryBound, Worker, worker_request};

const _: () = assert!(CERTIFICATE_SCHEMA_VERSION == 9);

/// The same three measurements excluded by the ordinary CLI comparison.
/// All other fields, including version, source name, algorithms, solver
/// witness, formal evidence and effects, participate in derived equality.
fn stable(mut cert: CertificateJson) -> CertificateJson {
    cert.capability.z3_rlimit_consumed = None;
    cert.capability.z3_cache_hits = 0;
    cert.capability.z3_cache_misses = 0;
    cert
}

fn certificate(obs: &Observation) -> CertificateJson {
    let compiled = obs.compilation();
    stable(CertificateJson::new(
        compiled.source_name.clone(),
        obs.source(),
        &compiled.wasm_inner,
        compiled.wasm_outer.as_deref(),
        compiled.primary_module_name().map(str::to_owned),
        compiled.module_names.clone(),
        &compiled.capability_report,
        &compiled.ownership_report,
        &compiled.formal_security_report,
        compiled.effects_required.clone(),
    ))
}

enum Execution {
    Local(Review),
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    Isolated(isolated::Isolated),
}

struct Installed {
    execution: Execution,
    certificate: CertificateJson,
}

impl Installed {
    fn run(
        &self,
        candidate: Candidate<'_>,
        public_input: &[u8],
        budget: u64,
        grants: &IoGrants,
    ) -> Result<ToolResult> {
        match &self.execution {
            Execution::Local(review) => invoke(public_input, budget, grants, || {
                let subject = review.resolve(candidate, public_input.len(), budget)?;
                if certificate(&subject.1) != self.certificate {
                    return Err(Failure::Certificate);
                }
                Ok(subject)
            }),
            #[cfg(any(target_os = "linux", target_os = "macos"))]
            Execution::Isolated(tool) => tool.run(
                candidate,
                public_input,
                budget,
                grants,
                &self.certificate,
                || Ok(()),
            ),
        }
    }
}

struct Slot {
    retiring: AtomicBool,
    installed: RwLock<Option<Installed>>,
}

/// Single writer for one tool. Dropping it also withdraws the current tool.
pub struct Controller {
    last: u64,
    active: Option<Arc<Slot>>,
}

/// Exclusive, single-use reservation. An error, cancellation or dropped
/// reservation leaves the tool offline and consumes the generation.
#[must_use]
pub struct Reload<'a>(&'a mut Controller);

/// Cloneable request capability for this publication only. No access to
/// operator state, the retained source, the certificate or a raw module.
#[derive(Clone)]
pub struct Endpoint(Weak<Slot>);

impl Controller {
    /// Restore the trusted high-water mark. Use zero only for a new tool.
    pub fn new(last_generation: u64) -> Self {
        Self {
            last: last_generation,
            active: None,
        }
    }

    /// Begin before reading or compiling replacement inputs. Even a stale
    /// operator update takes the tool offline. Never wrap a generation.
    pub fn begin(&mut self, generation: u64) -> Result<Reload<'_>> {
        self.withdraw();
        if generation <= self.last {
            return Err(Failure::Generation);
        }
        self.last = generation;
        Ok(Reload(self))
    }

    /// Close admission before waiting for outstanding executions. Upon
    /// return no previous execution is still using the installed subject.
    pub fn withdraw(&mut self) {
        if let Some(slot) = self.active.take() {
            slot.retiring.store(true, Ordering::SeqCst);
            // Even a poisoned slot can be cleared. Readers always refuse it.
            let mut guard = slot.installed.write().unwrap_or_else(|e| e.into_inner());
            guard.take();
        }
    }
}

impl Drop for Controller {
    fn drop(&mut self) {
        self.withdraw();
    }
}

impl Reload<'_> {
    /// Consume the operator's exact review, independently supplied companion
    /// and typed v9 certificate. Publish only after fresh revalidation.
    pub fn install(
        self,
        review: Review,
        companion: &[u8],
        supplied: CertificateJson,
    ) -> Result<Endpoint> {
        if self.0.last != review.policy.generation {
            return Err(Failure::Generation);
        }
        if companion != review.companion() {
            return Err(Failure::Companion);
        }
        let (contract, fresh, record) = review.fresh()?;
        let certificate = certificate(&fresh);
        if stable(supplied) != certificate {
            return Err(Failure::Certificate);
        }
        checked_image(contract, &fresh, &record)?;
        Ok(self.publish(Execution::Local(review), certificate))
    }

    fn publish(self, execution: Execution, certificate: CertificateJson) -> Endpoint {
        let slot = Arc::new(Slot {
            retiring: AtomicBool::new(false),
            installed: RwLock::new(Some(Installed {
                execution,
                certificate,
            })),
        });
        let endpoint = Endpoint(Arc::downgrade(&slot));
        self.0.active = Some(slot);
        endpoint
    }
}

impl Endpoint {
    fn with_current<T>(&self, use_tool: impl FnOnce(&Installed) -> Result<T>) -> Result<T> {
        let slot = self.0.upgrade().ok_or(Failure::Retired)?;
        // New arrivals cannot keep the withdrawing writer waiting. A
        // request queued before retirement must recheck after locking.
        if slot.retiring.load(Ordering::SeqCst) {
            return Err(Failure::Retired);
        }
        let guard = slot.installed.read().map_err(|_| Failure::Retired)?;
        if slot.retiring.load(Ordering::SeqCst) {
            return Err(Failure::Retired);
        }
        use_tool(guard.as_ref().ok_or(Failure::Retired)?)
    }

    /// Keep the read guard through comparison, fresh verification, module
    /// selection, execution and postconditions. Never fall back on failure.
    pub fn execute(
        &self,
        candidate: Candidate<'_>,
        public_input: &[u8],
        budget: u64,
        grants: &IoGrants,
    ) -> Result<ToolResult> {
        self.with_current(|live| live.run(candidate, public_input, budget, grants))
    }
}
