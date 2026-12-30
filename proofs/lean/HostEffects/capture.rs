//! Offline declarations only. Each profile describes separate invocations.
//! Never coalesce domains across providers or install these profiles.
#[path = "../HttpHost/contract.rs"]
mod network;
#[path = "../HostSources/contract.rs"]
mod sources;
#[path = "../KeyValue/contract.rs"]
mod store;
#[path = "../FileWrite/contract.rs"]
mod write;

use network::HttpContract;
use sources::SourcesContract;
use store::StorageContract;
use write::FileContract;

use sigil_abi::host_contract::{
    HostAccessMode::{Read, ReadWrite, Write},
    HostContractProfile, HostDomain, HostDomainAccess,
    HostDomainKind::{GuestMemory, Output, State},
    HostDomainScope,
    HostValueType::{I32, I64},
    OccurrenceVisibility, SecurityLabel,
};
use std::io::{self, Write as _};

fn csv(installed: &HostContractProfile) -> HostContractProfile {
    let mut op = installed
        .resolve("ffi", "fs_read", &[I32, I32], &[I64])
        .unwrap()
        .clone();
    assert_eq!(op.occurrence, OccurrenceVisibility::Internal);
    assert!(op.domains.is_empty());
    assert!(
        op.params
            .iter()
            .chain(&op.results)
            .all(|v| v.label == SecurityLabel::Internal)
    );
    let mut domains = Vec::new();
    for (name, kind, mode) in [
        ("file-bytes", State, Read),
        ("guest", GuestMemory, ReadWrite),
        ("handle", State, ReadWrite),
        ("instrumentation", Output, Write),
        ("namespace", State, ReadWrite),
        ("read-grants", State, Read),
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
    HostContractProfile::new("research-csv-read".into(), 1, domains, vec![op]).unwrap()
}

fn main() {
    let installed = sigil_runtime::ephemeral_host_profile();
    let raw = installed.canonical_bytes();
    let hex: String = raw.iter().map(|b| format!("{b:02x}")).collect();
    assert_eq!(hex, include_str!("host-v1.hex").trim());
    let mut out = io::stdout().lock();
    let mut covered = std::collections::BTreeSet::new();
    out.write_all(raw).unwrap();
    for profile in [
        csv(&installed),
        installed.file_write_v1().unwrap(),
        installed.storage_v1().unwrap(),
        installed.sources_v1().unwrap(),
        installed.http_v1().unwrap(),
    ] {
        assert!(
            installed
                .check_required_fingerprint(&profile.fingerprint())
                .is_err()
        );
        let bytes = profile.canonical_bytes();
        assert_eq!(
            bytes,
            HostContractProfile::decode(bytes)
                .unwrap()
                .canonical_bytes()
        );
        for op in profile.operations() {
            assert!(covered.insert(op.name.clone()));
            assert_eq!(op.module, "ffi");
        }
        out.write_all(bytes).unwrap();
    }
    assert_eq!(covered.len(), 11);
    let remaining = installed
        .operations()
        .iter()
        .filter(|x| !covered.contains(&x.name))
        .map(|x| x.name.as_str())
        .collect::<Vec<_>>();
    assert_eq!(
        remaining,
        ["crypto_sha256", "crypto_sha512", "fs_list", "z3_check"]
    );
    out.flush().unwrap();
}
