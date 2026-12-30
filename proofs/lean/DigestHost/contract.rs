//! Descriptive extension for two fixed digest operations, separate from
//! the security profile. This declaration is never installed or granted.
use sigil_abi::host_contract::{
    HostAccessMode::{ReadWrite, Write},
    HostContractError, HostContractProfile, HostDomain, HostDomainAccess,
    HostDomainKind::{GuestMemory, Output},
    HostDomainScope,
    HostValueType::{I32, I64},
    OccurrenceVisibility, SecurityLabel,
};

pub trait DigestContract {
    fn digest_v1(&self) -> Result<HostContractProfile, HostContractError>;
}

impl DigestContract for HostContractProfile {
    fn digest_v1(&self) -> Result<HostContractProfile, HostContractError> {
        let linked = sigil_runtime::ephemeral_host_profile();
        linked.check_required_fingerprint(&self.fingerprint())?;
        if self.canonical_bytes() != linked.canonical_bytes()
            || self.revision() != 1
            || !self.domains().is_empty()
            || self.operations().len() != 15
        {
            return Err(HostContractError::ProfileMismatch);
        }
        let domains = [("guest", GuestMemory), ("instrumentation", Output)]
            .map(|(name, kind)| HostDomain {
                name: name.into(),
                kind,
                scope: HostDomainScope::Shared,
                label: SecurityLabel::Secret,
            })
            .to_vec();
        let mut operations = Vec::new();
        for name in ["crypto_sha256", "crypto_sha512"] {
            let mut op = self.resolve("ffi", name, &[I32; 2], &[I64])?.clone();
            if op.occurrence != OccurrenceVisibility::Internal
                || !op.domains.is_empty()
                || op
                    .params
                    .iter()
                    .chain(&op.results)
                    .any(|x| x.label != SecurityLabel::Internal)
            {
                return Err(HostContractError::ProfileMismatch);
            }
            for (domain, mode) in [("guest", ReadWrite), ("instrumentation", Write)] {
                op.domains.push(HostDomainAccess {
                    domain: domain.into(),
                    mode,
                });
            }
            let build = |ds, operation| {
                HostContractProfile::new("research-digest".into(), 1, ds, vec![operation])
            };
            assert!(matches!(
                build(domains.clone(), op.clone()),
                Err(HostContractError::ResultFlow { result: 0 })
            ));
            op.results[0].label = SecurityLabel::Secret;
            let mut low = domains.clone();
            low[1].label = SecurityLabel::Internal;
            assert!(
                matches!(build(low,op.clone()),Err(HostContractError::DomainFlow{domain}) if domain=="instrumentation")
            );
            operations.push(op);
        }
        HostContractProfile::new("research-digest".into(), 1, domains, operations)
    }
}
