//! Offline operational signatures for the four HTTP imports. This separate
//! description is never installed on an engine and conveys no authority.
use sigil_abi::host_contract::{
    HostAccessMode::{Read, ReadWrite},
    HostContractError, HostContractProfile, HostDomain, HostDomainAccess,
    HostDomainKind::{GuestMemory, State},
    HostDomainScope,
    HostValueType::{I32, I64},
    OccurrenceVisibility, SecurityLabel,
};

pub trait HttpContract {
    fn http_v1(&self) -> Result<HostContractProfile, HostContractError>;
}

impl HttpContract for HostContractProfile {
    fn http_v1(&self) -> Result<HostContractProfile, HostContractError> {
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
            ("grant-copy", State),
            ("net-grants", State),
            ("network", State),
            ("secrets", State),
            ("workers", State),
        ]
        .into_iter()
        .map(|(name, kind)| HostDomain {
            name: name.into(),
            kind,
            scope: HostDomainScope::Shared,
            label: if name != "net-grants" {
                SecurityLabel::Secret
            } else {
                SecurityLabel::Internal
            },
        })
        .collect::<Vec<_>>();
        let mut operations = Vec::new();
        for (name, n) in [
            ("http_get", 2),
            ("http_post", 4),
            ("http_post_hdrs", 6),
            ("http_post_secret", 6),
        ] {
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
            let mut access = |key: &str, mode| {
                op.domains.push(HostDomainAccess {
                    domain: key.into(),
                    mode,
                })
            };
            access("guest", ReadWrite);
            access("grant-copy", ReadWrite);
            access("net-grants", Read);
            access("network", ReadWrite);

            access("workers", ReadWrite);
            // Every worker clones IoGrants including its secret values. The
            // private upper bound covers this even for non-substituting imports.
            access("secrets", Read);
            let mut low = domains.clone();
            low.iter_mut().find(|d| d.name == "guest").unwrap().label = SecurityLabel::Internal;
            let check =
                |ds| HostContractProfile::new("research-http".into(), 1, ds, vec![op.clone()]);
            assert!(
                matches!(check(low), Err(HostContractError::DomainFlow { domain }) if domain == "guest")
            );
            assert!(matches!(
                check(domains.clone()),
                Err(HostContractError::ResultFlow { result: 0 })
            ));
            op.results[0].label = SecurityLabel::Secret;
            operations.push(op);
        }
        HostContractProfile::new("research-http".into(), 1, domains, operations)
    }
}
