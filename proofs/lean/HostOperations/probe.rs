//! Offline correspondence with the pinned solver ABI. The six profiles
//! stay distinct. The table describes a model and is never installed.
use sigil_abi::host_contract::{
    HostAccessMode::{Read, ReadWrite, Write},
    HostContractProfile,
    HostDomainKind::{GuestMemory, Output, State},
    HostDomainScope,
    HostValueType::{I32, I64},
    OccurrenceVisibility,
    SecurityLabel::{Internal, Secret},
};
use std::{
    collections::BTreeSet,
    io::{self, Write as _},
};

fn suite(bytes: &[u8]) -> HostContractProfile {
    let installed = sigil_runtime::ephemeral_host_profile();
    assert_eq!(bytes.len(), 2753);
    assert_eq!(&bytes[..693], installed.canonical_bytes());
    assert_eq!(installed.operations().len(), 15);
    assert!(installed.domains().is_empty());
    let mut seen = BTreeSet::new();
    let mut read = None;
    for (start, end, name, count) in [
        (693, 974, "research-csv-read", 1),
        (974, 1269, "research-unix-file-write", 1),
        (1269, 1749, "research-kv", 3),
        (1749, 2118, "research-sources", 2),
        (2118, 2753, "research-http", 4),
    ] {
        let raw = &bytes[start..end];
        let p = HostContractProfile::decode(raw).unwrap();
        assert_eq!(p.canonical_bytes(), raw);
        assert_eq!(p.identity(), name);
        assert_eq!(p.revision(), 1);
        assert_eq!(p.operations().len(), count);
        assert!(
            installed
                .check_required_fingerprint(&p.fingerprint())
                .is_err()
        );
        let http = name == "research-http";
        for d in p.domains() {
            assert_eq!(d.scope, HostDomainScope::Shared);
            assert_eq!(
                d.label,
                if http && d.name != "net-grants" {
                    Secret
                } else {
                    Internal
                }
            );
        }
        for op in p.operations() {
            assert_eq!(op.module, "ffi");
            assert!(seen.insert(op.name.clone()));
            let args = vec![I32; op.params.len()];
            let actual = installed.resolve("ffi", &op.name, &args, &[I64]).unwrap();
            assert_eq!(p.resolve("ffi", &op.name, &args, &[I64]).unwrap(), op);
            assert_eq!(op.params, actual.params);
            assert!(actual.domains.is_empty() && !op.domains.is_empty());
            assert_eq!(actual.occurrence, OccurrenceVisibility::Internal);
            assert_eq!(op.occurrence, actual.occurrence);
            assert!(
                actual
                    .params
                    .iter()
                    .chain(&actual.results)
                    .all(|v| v.label == Internal)
            );
            assert_eq!(op.results[0].label, if http { Secret } else { Internal });
        }
        if start == 693 {
            read = Some(p)
        }
    }
    assert_eq!(
        installed
            .operations()
            .iter()
            .filter(|o| !seen.contains(&o.name))
            .map(|o| o.name.as_str())
            .collect::<Vec<_>>(),
        ["crypto_sha256", "crypto_sha512", "fs_list", "z3_check"]
    );
    read.unwrap()
}

fn main() {
    let csv = suite(include_bytes!("profiles.bin"));
    let op = csv.resolve("ffi", "fs_read", &[I32, I32], &[I64]).unwrap();
    assert_eq!(op.domains.len(), 6);
    assert_eq!(csv.domains().len(), 6);
    let uses = |name, kind, mode| {
        let i = csv
            .domains()
            .iter()
            .position(|d| d.name == name && d.kind == kind)
            .unwrap();
        let access = &op.domains[i];
        assert_eq!(access.domain, name);
        assert!(access.mode == mode || access.mode == ReadWrite);
        u8::try_from(2 * i).unwrap() + u8::from(mode == Write)
    };
    let file = uses("file-bytes", State, Read);
    let input = uses("guest", GuestMemory, Read);
    let output = uses("guest", GuestMemory, Write);
    let handle = uses("handle", State, Read);
    let update = uses("handle", State, Write);
    let log = uses("instrumentation", Output, Write);
    let lookup = uses("namespace", State, Read);
    let edit = uses("namespace", State, Write);
    let grant = uses("read-grants", State, Read);
    // CSV events, shim actions, IO records, then external namespace changes.
    let rows: [&[u8]; 26] = [
        &[input],
        &[lookup],
        &[lookup],
        &[grant],
        &[lookup, update],
        &[file, handle, update],
        &[output],
        &[output],
        &[],
        &[input],
        &[input],
        &[grant],
        &[log],
        &[input],
        &[input, output],
        &[output],
        &[output],
        &[],
        &[],
        &[file, handle, update],
        &[file, handle, update],
        &[handle, update],
        &[handle, update],
        &[handle, update],
        &[handle, update],
        &[edit],
    ];
    let mut table = vec![1, 26];
    for row in rows {
        table.push(u8::try_from(row.len()).unwrap());
        table.extend_from_slice(row);
    }
    io::stdout().lock().write_all(&table).unwrap();
}
