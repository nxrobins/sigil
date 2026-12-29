//! Detached operator approval for the single, fixed Public execution profile.
//! Keys and replay pins arrive through trusted operator configuration only.
//! A signature grants no guest authority and never replaces fresh verification.
use super::{
    Candidate, CertificateJson, Domain, DurableController, DurableEndpoint, DurableReload, Failure,
    IoGrants, Path, Policy, Result, ToolResult, Worker,
};
use ring::signature::{ED25519, UnparsedPublicKey};
use sha2::{Digest, Sha256};

#[derive(Clone, Copy)]
struct Trust {
    key: [u8; 32],
    report: [u8; 32],
}

pub(in super::super) struct Approval {
    trust: Trust,
    domain: Domain,
    signature: [u8; 64],
}

impl Approval {
    // Reconstruct the entire message from live fields. No manifest parser,
    // supplied verdict, or request-selected key on the execution path.
    pub(in super::super) fn verify(
        &self,
        worker: [u8; 32],
        name: &str,
        source: &str,
        certificate: &[u8],
        companion: &[u8; 189],
    ) -> Result<()> {
        let mut message = b"SIGIL-APPROVAL\x01".to_vec();
        // Policy::check and Worker::pin reject other targets. The Darwin
        // profile explicitly relies on an external memory boundary.
        message.push(if cfg!(target_os = "macos") { 1 } else { 2 });
        message.extend(self.trust.key);
        message.extend(self.domain);
        message.extend(self.trust.report);
        message.extend(worker);
        message.extend(crate::ephemeral_host_profile().fingerprint());
        message.extend(Sha256::digest(name.as_bytes()));
        message.extend(Sha256::digest(source.as_bytes()));
        message.extend(Sha256::digest(certificate));
        message.extend(companion);
        UnparsedPublicKey::new(&ED25519, self.trust.key)
            .verify(&message, &self.signature)
            .map_err(|_| Failure::Approval)
    }
}

/// Operator-only owner. Its persistent record roles cannot be opened by
/// the unsigned controller. Rotation requires withdrawal and a new owner.
pub struct SignedController {
    owner: DurableController,
    worker: Worker,
    trust: Trust,
}

#[must_use]
pub struct SignedReload<'a> {
    pending: DurableReload<'a>,
    worker: &'a Worker,
    policy: Policy,
    trust: Trust,
}

/// Opaque, cloneable handle to one signed publication. No downgrade API.
#[derive(Clone)]
pub struct SignedEndpoint(DurableEndpoint);

impl SignedController {
    /// New tools only. Protect both paths as for DurableController.
    pub fn provision(ledger: &Path, anchor: &Path, domain: [u8; 32]) -> Result<()> {
        DurableController::provision_mode(ledger, anchor, domain, true)
    }

    /// The key must be an authentic, valid operator-generated Ed25519
    /// verification key. Pin the exact reviewed report independently of
    /// the supplied release. Never read these values from a request.
    pub fn open(
        ledger: &Path,
        anchor: &Path,
        domain: [u8; 32],
        minimum: u64,
        worker: Worker,
        key: [u8; 32],
        report: [u8; 32],
    ) -> Result<Self> {
        if key == [0; 32] || report == [0; 32] {
            return Err(Failure::Approval);
        }
        Ok(Self {
            owner: DurableController::open_mode(ledger, anchor, domain, minimum, true)?,
            worker,
            trust: Trust { key, report },
        })
    }

    /// Start every replacement here before loading even a signature.
    pub fn begin(&mut self, policy: Policy) -> Result<SignedReload<'_>> {
        let pending = self.owner.begin(policy.generation)?;
        policy.check()?;
        Ok(SignedReload {
            pending,
            policy,
            trust: self.trust,
            worker: &self.worker,
        })
    }

    pub fn withdraw(&mut self) {
        self.owner.withdraw();
    }
}

impl SignedReload<'_> {
    /// The detached signature covers the normalized v9 encoding, complete
    /// companion and installed context. Only an isolated launch is possible.
    pub fn install(
        self,
        chosen: Candidate<'_>,
        record: &[u8],
        supplied: CertificateJson,
        signature: &[u8],
    ) -> Result<SignedEndpoint> {
        let approval = Approval {
            trust: self.trust,
            domain: self.pending.lease.domain,
            signature: signature.try_into().map_err(|_| Failure::Approval)?,
        };
        self.pending
            .install(
                self.worker,
                self.policy,
                chosen,
                record,
                supplied,
                Some(Box::new(approval)),
            )
            .map(SignedEndpoint)
    }
}

impl SignedEndpoint {
    pub fn execute(
        &self,
        candidate: Candidate<'_>,
        public_input: &[u8],
        budget: u64,
        grants: &IoGrants,
    ) -> Result<ToolResult> {
        self.0.execute(candidate, public_input, budget, grants)
    }
}
