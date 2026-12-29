//! Descriptive extension for a single Unix file operation, separate from
//! the security profile. This declaration is never installed or granted.
use sigil_abi::host_contract::{
    HostAccessMode::{Read, ReadWrite, Write},
    HostContractError, HostContractProfile, HostDomain, HostDomainAccess,
    HostDomainKind::{GuestMemory, Output, State},
    HostDomainScope,
    HostValueType::{I32, I64},
    OccurrenceVisibility, SecurityLabel,
};

pub trait FileContract {
    fn file_write_v1(&self) -> Result<HostContractProfile, HostContractError>;
}

impl FileContract for HostContractProfile {
    fn file_write_v1(&self) -> Result<HostContractProfile, HostContractError> {
        let linked = sigil_runtime::ephemeral_host_profile();
        linked.check_required_fingerprint(&self.fingerprint())?;
        if !cfg!(unix)
            || self.canonical_bytes() != linked.canonical_bytes()
            || self.revision() != 1
            || !self.domains().is_empty()
            || self.operations().len() != 15
        {
            return Err(HostContractError::ProfileMismatch);
        }
        let mut op = self.resolve("ffi", "fs_write", &[I32; 4], &[I64])?.clone();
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
        // Coarse shared upper bounds. FileWrite.history refines their use
        // for one isolated call on nonsecret synthetic data.
        let mut domains = Vec::new();
        for (name, kind, mode) in [
            ("guest", GuestMemory, Read),
            ("write-grants", State, Read),
            ("namespace", State, ReadWrite),
            ("file-bytes", State, Write),
            ("handle", State, ReadWrite),
            ("instrumentation", Output, Write),
        ] {
            domains.push(HostDomain {
                name: name.into(),
                kind,
                scope: HostDomainScope::Shared,
                label: SecurityLabel::Internal,
            });
            op.domains.push(HostDomainAccess {
                domain: name.into(),
                mode,
            });
        }
        HostContractProfile::new("research-unix-file-write".into(), 1, domains, vec![op])
    }
}
