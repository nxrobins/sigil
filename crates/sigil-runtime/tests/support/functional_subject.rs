//! Fixed Public compiler fixtures for the cross-process tests.
use sigil_compiler::{CompilerContext, certificate::CertificateJson, functional::observe};
use sigil_runtime::{
    ephemeral::pilot::{
        Contract,
        companion::{Candidate, Policy, Review},
    },
    ephemeral_host_profile,
};

pub(super) struct Subject {
    pub(super) policy: Policy,
    pub(super) source: &'static str,
    pub(super) bytes: Vec<u8>,
    pub(super) companion: Vec<u8>,
    pub(super) cert: CertificateJson,
}

impl Subject {
    // The trusted build runs separately from both admission and use.
    pub(super) fn build(generation: u64, source: &'static str) -> Self {
        let ctx = CompilerContext::with_host_profile(ephemeral_host_profile());
        let obs = observe("pilot.sigil", source, &ctx).unwrap();
        let c = obs.compilation();
        let cert = CertificateJson::new(
            c.source_name.clone(),
            source,
            &c.wasm_inner,
            c.wasm_outer.as_deref(),
            c.primary_module_name().map(str::to_owned),
            c.module_names.clone(),
            &c.capability_report,
            &c.ownership_report,
            &c.formal_security_report,
            c.effects_required.clone(),
        );
        let bytes = obs.artifact().unwrap().bytes().to_vec();
        let policy = Policy {
            contract: if source == super::ECHO {
                Contract::Echo
            } else {
                Contract::FirstLine
            },
            generation,
            max_public_bytes: 4096,
            max_budget: 4097,
        };
        let companion = Review::new(policy, obs).unwrap().companion().to_vec();
        Self {
            policy,
            source,
            bytes,
            companion,
            cert,
        }
    }

    pub(super) fn candidate(&self) -> Candidate<'_> {
        Candidate {
            name: "pilot.sigil",
            source: self.source,
            companion: &self.companion,
        }
    }
}
