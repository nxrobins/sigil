//! Offline operational signatures for the two time and randomness imports. This separate
//! description is never installed on an engine and conveys no authority.
use sigil_abi::host_contract::{
    HostAccessMode::{Read, ReadWrite, Write},
    HostContractError, HostContractProfile, HostDomain, HostDomainAccess,
    HostDomainKind::{GuestMemory, Output, State},
    HostDomainScope,
    HostValueType::{I32, I64},
    OccurrenceVisibility, SecurityLabel,
};

pub trait SourcesContract {
    fn sources_v1(&self) -> Result<HostContractProfile, HostContractError>;
}

impl SourcesContract for HostContractProfile {
    fn sources_v1(&self) -> Result<HostContractProfile, HostContractError> {
        let linked = sigil_runtime::ephemeral_host_profile();
        linked.check_required_fingerprint(&self.fingerprint())?;
        if self.canonical_bytes() != linked.canonical_bytes()
            || self.revision() != 1
            || self.operations().len() != 15
            || !self.domains().is_empty()
        {
            return Err(HostContractError::ProfileMismatch);
        }
        let domains = [
            ("clock-grants", State),
            ("entropy", State),
            ("guest", GuestMemory),
            ("instrumentation", Output),
            ("random-grants", State),
            ("seed-state", State),
            ("wall", State),
        ]
        .into_iter()
        .map(|(name, kind)| HostDomain {
            name: name.into(),
            kind,
            scope: HostDomainScope::Shared,
            label: SecurityLabel::Internal,
        })
        .collect();
        let mut operations = Vec::new();
        for (name, n) in [("random_bytes", 1), ("time_now", 0)] {
            let mut op = self.resolve("ffi", name, &[I32][..n], &[I64])?.clone();
            if op.occurrence != OccurrenceVisibility::Internal
                || !op.domains.is_empty()
                || op
                    .params
                    .iter()
                    .chain(&op.results)
                    .any(|v| v.label != SecurityLabel::Internal)
            {
                return Err(HostContractError::ProfileMismatch);
            }
            let mut access = |key: &str, mode| {
                op.domains.push(HostDomainAccess {
                    domain: key.into(),
                    mode,
                })
            };
            if name == "time_now" {
                access("clock-grants", Read);
                access("instrumentation", Write);
                access("wall", Read);
            } else {
                access("entropy", ReadWrite);
                access("guest", ReadWrite);
                access("instrumentation", Write);
                access("random-grants", Read);
                access("seed-state", ReadWrite);
            }
            operations.push(op);
        }
        HostContractProfile::new("research-sources".into(), 1, domains, operations)
    }
}
