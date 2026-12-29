//! Trusted offline exercise of the original compiler, profile and host.
//! Launch only in a new private working directory on a stable local filesystem.
mod contract;
use contract::FileContract;
use sigil_abi::host_contract::HostContractProfile;
use sigil_compiler::{CompileOptions, CompilerContext, compile_named_module_with_context};
use sigil_runtime::{FsGrant, FsWriteGrant, IoGrants, ToolError, execute_ephemeral};
use std::{
    fs,
    io::{self, Write},
    path::Path,
};

fn hex(xs: &[u8]) -> String {
    xs.iter().map(|b| format!("{b:02x}")).collect()
}

fn capture() -> Vec<u8> {
    let profile = sigil_runtime::ephemeral_host_profile();
    let host = profile.canonical_bytes();
    assert_eq!(hex(host), include_str!("host-v1.hex").trim());
    let spec = profile.file_write_v1().unwrap();
    assert!(
        profile
            .check_required_fingerprint(&spec.fingerprint())
            .is_err()
    );
    assert!(spec.file_write_v1().is_err());
    assert_eq!(
        HostContractProfile::decode(spec.canonical_bytes())
            .unwrap()
            .canonical_bytes(),
        spec.canonical_bytes()
    );
    let ctx = CompilerContext::with_host_profile(HostContractProfile::decode(host).unwrap());
    let v = compile_named_module_with_context(
        "proofs/lean/FileWrite/write.sigil",
        include_str!("write.sigil"),
        CompileOptions::default(),
        &ctx,
    )
    .unwrap();
    assert!(v.capability_report.solver_verified);
    assert_eq!(v.formal_security_report.model_version, 9);
    assert_eq!(v.effects_required, ["FFI", "FsIO", "Unsafe"]);
    assert_eq!(v.fuel_plan.inserted_sites, 0);
    assert!(v.fuel_plan.is_workload_ceiling);
    assert_eq!(v.fuel_plan.recommended_budget, 128);
    let outer = v.wasm_outer.unwrap();
    assert_eq!((v.wasm_inner.len(), outer.len()), (297, 282));
    [v.wasm_inner.as_slice(), &outer, spec.canonical_bytes()].concat()
}

const SENTINEL: &[u8] = b"previous content";

fn call(wasm: &[u8], grants: &IoGrants, tag: &str, path: &[u8; 8], body: &[u8], code: i64) {
    let input = [path.as_slice(), body].concat();
    let result = execute_ephemeral(wasm, &input, 128, grants);
    match result {
        Ok(v) => {
            assert_eq!(code, 0, "{tag}");
            assert!(v.output.is_empty());
            assert_eq!(v.fuel_consumed, 0);
        }
        Err(ToolError::Trapped { message }) if code < 0 => {
            assert_eq!(message, format!("tool returned error ({})", -code), "{tag}")
        }
        other => panic!("unexpected {tag} result {other:?}"),
    }
    assert_eq!(
        fs::read("out/data").unwrap(),
        if code == 0 { body } else { SENTINEL },
        "{tag}"
    );
    assert_eq!(fs::read("out2/dat").unwrap(), SENTINEL);
    assert!(Path::new("out/fold").is_dir());
    assert!(!Path::new("nil").exists());
    let id = if body.len() < 16 {
        hex(body)
    } else {
        format!("+{}", body.len())
    };
    println!("{tag} {id} {code}");
}

fn exercise(wasm: &[u8]) {
    fs::create_dir("out").unwrap();
    fs::create_dir("out2").unwrap();
    fs::create_dir("out/fold").unwrap();
    fs::write("out2/dat", SENTINEL).unwrap();
    let root = fs::canonicalize("out").unwrap();
    let read = IoGrants {
        fs: vec![FsGrant { root: root.clone() }],
        ..Default::default()
    };
    let write = IoGrants {
        fs_write: vec![FsWriteGrant { root }],
        ..Default::default()
    };
    let none = IoGrants::none();
    let dst = b"out/data";
    let sample = &[255, 0, 10];
    call(wasm, &write, "create", dst, sample, 0);
    fs::write("out/data", SENTINEL).unwrap();
    call(wasm, &none, "absent", dst, sample, -403);
    call(wasm, &read, "read", dst, sample, -403);
    call(wasm, &write, "sibling", b"out2/dat", sample, -403);
    call(wasm, &write, "directory", b"out/fold", sample, -500);
    call(wasm, &none, "missing", b"nil/data", sample, -404);
    call(wasm, &write, "utf8", b"out/dat\xff", sample, -400);
    let bytes = vec![255; 5242881];
    call(wasm, &write, "large", dst, &bytes, -413);
    call(wasm, &none, "order", b"nil/data", &bytes, -413);
    call(wasm, &none, "first", b"out/dat\xff", &bytes, -400);
    call(wasm, &write, "cap", dst, &bytes[..5242880], 0);
    for n in 0..=4 {
        for v in 0..(1usize << (2 * n)) {
            let body: Vec<_> = (0..n)
                .rev()
                .map(|i| [0, 10, 13, 255][(v >> (2 * i)) & 3])
                .collect();
            call(wasm, &write, "overwrite", dst, &body, 0);
        }
    }
}
fn main() {
    let image = capture();
    match std::env::args().nth(1).as_deref() {
        Some("capture") => io::stdout().lock().write_all(&image).unwrap(),
        Some("exercise") => {
            assert_eq!(image, fs::read("reviewed.bin").unwrap());
            exercise(&image[297..579]);
        }
        _ => panic!("expected capture or exercise"),
    }
}
