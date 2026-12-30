//! Capture only the fixed directory guest using the installed solver profile.
mod contract;
use contract::DirectoryContract;
use sigil_abi::host_contract::HostContractProfile;
use sigil_compiler::{CompileOptions, CompilerContext, compile_named_module_with_context};
use std::io::{self, Write};

fn main() {
    let host = sigil_runtime::ephemeral_host_profile();
    let profile = host.canonical_bytes();
    let spec = host.directory_v1().unwrap();
    let bytes = spec.canonical_bytes();
    assert!(
        host.check_required_fingerprint(&spec.fingerprint())
            .is_err()
    );
    assert!(spec.directory_v1().is_err());
    assert_eq!(
        HostContractProfile::decode(bytes)
            .unwrap()
            .canonical_bytes(),
        bytes
    );
    let ctx = CompilerContext::with_host_profile(HostContractProfile::decode(profile).unwrap());
    let mut out = io::stdout().lock();
    let source = include_str!("list.sigil");
    let guest = compile_named_module_with_context(
        "proofs/lean/DirectoryHost/list.sigil".to_owned(),
        source,
        CompileOptions::default(),
        &ctx,
    )
    .unwrap();
    assert!(guest.capability_report.solver_verified);
    assert_eq!(guest.formal_security_report.model_version, 9);
    assert_eq!(guest.effects_required, ["Alloc", "FFI", "FsIO", "Unsafe"]);
    assert_eq!(guest.fuel_plan.inserted_sites, 0);
    assert_eq!(guest.fuel_plan.recommended_budget, 128);
    assert!(guest.fuel_plan.is_workload_ceiling);
    let outer = guest.wasm_outer.unwrap();
    assert_eq!((guest.wasm_inner.len(), outer.len()), (297, 239));
    exercise(&outer);
    out.write_all(&guest.wasm_inner).unwrap();
    out.write_all(&outer).unwrap();
    out.write_all(bytes).unwrap();
    out.flush().unwrap();
}

fn exercise(guest: &[u8]) {
    use sigil_runtime::{FsGrant, IoGrants, ToolError, execute_ephemeral};
    use std::ffi::OsString;
    use std::fs;
    use std::os::unix::ffi::OsStringExt;
    // The replay worker supplies a fresh, private directory.
    fs::create_dir("fixture").unwrap();
    let dir = fs::canonicalize("fixture").unwrap();
    let grants = IoGrants {
        fs: vec![FsGrant { root: dir.clone() }],
        ..Default::default()
    };
    let call = |input: &[u8], allow: bool| {
        let none = IoGrants::default();
        match execute_ephemeral(guest, input, 1_000_000, if allow { &grants } else { &none }) {
            Ok(r) => Ok(r.output),
            Err(ToolError::Trapped { message }) => Err(message),
            other => panic!("unexpected result {other:?}"),
        }
    };
    let trap = |n| Err(format!("tool returned error ({n})"));
    assert_eq!(call(b"fixture", true), Ok(vec![]));
    assert_eq!(call(b"fixture", false), trap(403));
    assert_eq!(call(b"fixture/missing", false), trap(404));
    assert_eq!(call(b"\xff", true), trap(400));
    assert_eq!(call(&vec![97; 65537], true), trap(413));
    fs::create_dir(dir.join("sub")).unwrap();
    for name in [
        b"z" as &[u8],
        b"a\nb",
        b"\xef\xbf\xbd",
        b"\xf0\x90\x80\x80",
        b".hide",
    ] {
        fs::write(dir.join(OsString::from_vec(name.to_vec())), []).unwrap();
    }
    let expected = ".hide\na\nb\nsub\nz\n\u{fffd}\n\u{10000}"
        .as_bytes()
        .to_vec();
    assert_eq!(call(b"fixture", true), Ok(expected.clone()));
    assert_eq!(call(b"fixture/sub/..", true), Ok(expected));
    assert_eq!(call(b"fixture/z", true), trap(404));
}
