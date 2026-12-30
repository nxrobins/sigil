//! Offline operational signatures for the three KV calls. This separate
//! description is never installed on an engine and conveys no authority.
use sigil_abi::host_contract::{
    HostAccessMode::{Read, ReadWrite, Write},
    HostContractError, HostContractProfile, HostDomain, HostDomainAccess,
    HostDomainKind::{GuestMemory, Output, State},
    HostDomainScope,
    HostValueType::{I32, I64},
    OccurrenceVisibility, SecurityLabel,
};

pub trait StorageContract {
    fn storage_v1(&self) -> Result<HostContractProfile, HostContractError>;
}

impl StorageContract for HostContractProfile {
    fn storage_v1(&self) -> Result<HostContractProfile, HostContractError> {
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
            ("guest", GuestMemory),
            ("instrumentation", Output),
            ("published", State),
            ("read-grants", State),
            ("temporary", State),
            ("write-grants", State),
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
        for (name, n) in [("kv_delete", 4), ("kv_get", 4), ("kv_put", 6)] {
            let mut op = self.resolve("ffi", name, &[I32; 6][..n], &[I64])?.clone();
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
            let read = name == "kv_get";
            let mut access = |key: &str, mode| {
                op.domains.push(HostDomainAccess {
                    domain: key.into(),
                    mode,
                })
            };
            access("guest", if read { ReadWrite } else { Read });
            access("instrumentation", Write);
            access("published", if read { Read } else { ReadWrite });
            access(if read { "read-grants" } else { "write-grants" }, Read);
            if name == "kv_put" {
                access("temporary", ReadWrite);
            }
            operations.push(op);
        }
        HostContractProfile::new("research-kv".into(), 1, domains, operations)
    }
}
