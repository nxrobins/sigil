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

pub trait DirectoryContract {
    fn directory_v1(&self) -> Result<HostContractProfile, HostContractError>;
}

impl DirectoryContract for HostContractProfile {
    fn directory_v1(&self) -> Result<HostContractProfile, HostContractError> {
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
        let mut op = self.resolve("ffi", "fs_list", &[I32; 2], &[I64])?.clone();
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
        // A separate conservative upper bound. Every result, allocation
        // and trace stays private until disclosure is explicitly reviewed.
        let mut domains = Vec::new();
        for (name, kind, mode) in [
            ("guest", GuestMemory, ReadWrite),
            ("read-grants", State, Read),
            ("namespace", State, ReadWrite),
            ("entries", State, Read),
            ("handle", State, ReadWrite),
            ("instrumentation", Output, Write),
        ] {
            domains.push(HostDomain {
                name: name.into(),
                kind,
                scope: HostDomainScope::Shared,
                label: SecurityLabel::Secret,
            });
            op.domains.push(HostDomainAccess {
                domain: name.into(),
                mode,
            });
        }
        let build = |ds, operation| {
            HostContractProfile::new("research-unix-list".into(), 1, ds, vec![operation])
        };
        assert!(matches!(
            build(domains.clone(), op.clone()),
            Err(HostContractError::ResultFlow { result: 0 })
        ));
        op.results[0].label = SecurityLabel::Secret;
        for name in ["guest", "instrumentation"] {
            let mut low = domains.clone();
            low.iter_mut().find(|d| d.name == name).unwrap().label = SecurityLabel::Internal;
            assert!(
                matches!(build(low,op.clone()),Err(HostContractError::DomainFlow{domain}) if domain==name)
            );
        }
        build(domains, op)
    }
}
