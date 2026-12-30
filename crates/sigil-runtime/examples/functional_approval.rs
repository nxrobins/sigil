//! Test-only bridge from a completed local replay. This harness uses a
//! disposable test key for three Public images and one source-only edit.
//! The trusted build supplies the worker in the same target directory.
#![forbid(unsafe_code)]

#[cfg(any(target_os = "macos", target_os = "linux"))]
#[path = "../tests/support/functional_subject.rs"]
mod functional_subject;

#[cfg(any(target_os = "macos", target_os = "linux"))]
const ECHO: &str = include_str!("../../../tools/task001_echo.sigil");

#[cfg(any(target_os = "macos", target_os = "linux"))]
fn main() {
    use sigil_runtime::{
        IoGrants,
        ephemeral::pilot::companion::{MemoryBound, SignedController, Worker},
    };
    use std::{fs, io::Read, os::unix::fs::PermissionsExt};

    let name = std::env::args().nth(1).unwrap();
    if name == "--admission" {
        compare_admission();
        return;
    }
    if name == "--library" {
        use sigil_runtime::ephemeral::pilot::companion::required::{Required, Route};
        let config = std::env::args_os().nth(2).unwrap();
        let source = include_str!("../../../docs/formal/functional/fixtures/first_line.sigil");
        let Ok(installed) = Required::open(config.as_ref(), Route::Library) else {
            std::process::exit(1);
        };
        let installed = installed.calls();
        for presented in [None, Some(ECHO), Some("")] {
            assert!(
                installed
                    .execute(presented, b"", 1, &IoGrants::none())
                    .is_err()
            );
        }
        let granted = IoGrants {
            time: vec![sigil_runtime::TimeGrant::Frozen(7)],
            ..IoGrants::none()
        };
        assert!(installed.execute(Some(source), b"", 1, &granted).is_err());
        assert!(
            installed
                .execute(Some(source), b"a\nb", 3, &IoGrants::none())
                .is_err()
        );
        let result = installed
            .execute(Some(source), b"a\nb", 4, &IoGrants::none())
            .unwrap();
        assert_eq!(result.output, b"a\n");
        assert_eq!(result.fuel_consumed, 2);
        println!("required library fixture");
        return;
    }
    let source = match name.as_str() {
        "echo" => ECHO,
        "line" => include_str!("../../../docs/formal/functional/fixtures/first_line.sigil"),
        "unbound" => concat!(
            include_str!("../../../docs/formal/functional/fixtures/first_line.sigil"),
            "\n"
        ),
        "advance" => include_str!("../../../docs/formal/functional/pilot/advance_first.sigil"),
        _ => panic!("unknown test subject"),
    };
    let mut data = Vec::new();
    std::io::stdin().take(382).read_to_end(&mut data).unwrap();
    assert_eq!(data.len(), 381);
    let (key, domain, report, digest) = (
        data[..32].try_into().unwrap(),
        data[32..64].try_into().unwrap(),
        data[64..96].try_into().unwrap(),
        data[96..128].try_into().unwrap(),
    );
    let binary = std::env::current_exe()
        .unwrap()
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .join("sigil-functional-worker");
    let dir = || {
        tempfile::Builder::new()
            .permissions(fs::Permissions::from_mode(0o700))
            .tempdir()
            .unwrap()
    };
    let (state, anchor, stage) = (dir(), dir(), dir());
    let (l, a) = (state.path().join("ledger"), anchor.path().join("anchor"));
    let memory = if cfg!(target_os = "macos") {
        MemoryBound::External
    } else {
        MemoryBound::AddressSpace
    };
    let worker = Worker::pin(&binary, digest, stage.path(), memory).unwrap();
    SignedController::provision(&l, &a, domain).unwrap();
    let mut owner = SignedController::open(&l, &a, domain, 0, worker, key, report).unwrap();
    let mut fixture = functional_subject::Subject::build(7, source);
    fixture.policy.max_public_bytes = 64;
    fixture.policy.max_budget = 100;
    fixture.companion = data[128..317].to_vec();
    let ep = owner
        .begin(fixture.policy)
        .unwrap()
        .install(
            fixture.candidate(),
            &fixture.bytes,
            fixture.cert.clone(),
            &data[317..],
        )
        .unwrap();
    let result = ep
        .execute(fixture.candidate(), b"a\nb", 4, &IoGrants::none())
        .unwrap();
    let (expected, fuel) = if name == "echo" {
        (&b"a\nb"[..], 0)
    } else {
        (&b"a\n"[..], 2)
    };
    assert_eq!(result.output, expected);
    assert_eq!(result.fuel_consumed, fuel);
    owner.withdraw();
    assert!(
        ep.execute(fixture.candidate(), b"", 4, &IoGrants::none())
            .is_err()
    );
    println!("approved test fixture {name}");
}

#[cfg(any(target_os = "macos", target_os = "linux"))]
use sigil_runtime::{
    CapGrant, FsGrant, FsWriteGrant, IoGrants, KvGrant, KvWriteGrant, NetGrant, RandomGrant,
    SecretGrant, TimeGrant, Z3Grant,
};

#[cfg(any(target_os = "macos", target_os = "linux"))]
#[path = "../tests/support/functional_grants.rs"]
mod functional_grants;

// Run the same ordered calls as Functional/AdmissionReplay.lean using
// independently signed fixtures. Only the scratch ledger is changed.
#[cfg(any(target_os = "macos", target_os = "linux"))]
fn compare_admission() {
    use sigil_runtime::ephemeral::pilot::companion::required::{Required, Route};
    use std::{collections::BTreeMap, fs, os::unix::fs::PermissionsExt};

    let mut args = std::env::args().skip(2);
    let config = args.next().unwrap();
    let name = args.next().unwrap();
    let text = match name.as_str() {
        "echo" => ECHO,
        "line" => include_str!("../../../docs/formal/functional/fixtures/first_line.sigil"),
        "advance" => include_str!("../../../docs/formal/functional/pilot/advance_first.sigil"),
        _ => panic!("unknown test subject"),
    };
    let mut op: BTreeMap<String, String> =
        serde_json::from_slice(&fs::read(config).unwrap()).unwrap();
    let dir = || {
        tempfile::Builder::new()
            .permissions(fs::Permissions::from_mode(0o700))
            .tempdir()
            .unwrap()
    };
    let (scratch, backup) = (dir(), dir());
    let ledger = scratch.path().join("ledger");
    let config = scratch.path().join("operator.json");
    op.insert("ledger".into(), ledger.to_str().unwrap().into());
    op.insert(
        "anchor".into(),
        backup.path().join("anchor").to_str().unwrap().into(),
    );
    let route = op["route"].as_str();
    let (kind, shown) = match route {
        "forge" => (Route::Forge, None),
        "serve" => (Route::Serve(100), None),
        "mcp" => (Route::Mcp, Some(text)),
        "library" => (Route::Library, Some(text)),
        _ => panic!("unknown route"),
    };
    fs::write(&config, serde_json::to_vec(&op).unwrap()).unwrap();
    fs::set_permissions(&config, fs::Permissions::from_mode(0o600)).unwrap();
    Required::provision(&config).unwrap();
    let owner = Required::open(&config, kind).unwrap();
    let handle = owner.calls().clone();
    let check = |label: &str, source: Option<&str>, input: &[u8], budget, grants: &IoGrants| {
        let result = match handle.execute(source, input, budget, grants) {
            Ok(a) => format!("ok {} {:?}", a.fuel_consumed, a.output).replace(", ", ","),
            Err(why) => why.code().to_owned(),
        };
        println!("Call {name} {route} {label} {result}");
    };
    let input = &[255, 10, 0];
    let wrong = if shown.is_some() { None } else { Some(text) };
    let empty = IoGrants::none();
    check("through", shown, input, 100, &empty);
    check("empty", shown, &[], 100, &empty);
    check("noLF", shown, &[0, 13, 255], 100, &empty);
    check("limit", shown, &[65; 64], 100, &empty);
    check("excess", shown, &[65; 65], 100, &empty);
    check("huge", shown, &[65; 4097], 100, &empty);
    for (label, budget) in [
        ("minimum", 4),
        ("short", 3),
        ("zero", 0),
        ("over", 101),
        ("maximum", u64::MAX),
    ] {
        check(label, shown, input, budget, &empty);
    }
    check("presence", wrong, input, 100, &empty);
    check("emptySource", Some(""), input, 100, &empty);
    check("newline", Some(&format!("{text}\n")), input, 100, &empty);
    check("largeSource", Some(&"a".repeat(65537)), input, 100, &empty);

    for (label, g) in functional_grants::grant_cases() {
        check(label, shown, input, 100, &g);
    }
    check("alive", shown, input, 100, &empty);
    let saved = fs::read(&ledger).unwrap();
    fs::write(&ledger, b"partial").unwrap();
    check(
        "loss",
        shown,
        input,
        100,
        &IoGrants {
            secret: vec![SecretGrant {
                name: "token".into(),
                value: vec![2],
            }],
            ..empty.clone()
        },
    );
    fs::write(&ledger, saved).unwrap();
    check("stillLost", shown, input, 100, &empty);
    check("beforeLease", wrong, input, 100, &empty);
    check("afterLease", Some(""), input, 100, &empty);
    drop(owner);
    check("retired", shown, input, 100, &empty);
}

#[cfg(not(any(target_os = "macos", target_os = "linux")))]
fn main() {
    std::process::exit(1);
}
