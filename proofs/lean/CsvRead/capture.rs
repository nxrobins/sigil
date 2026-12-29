//! Print the four exact modules in fixture order. No guest runs here.
use sigil_compiler::{
    CompileOptions, CompilerContext, compile_named_module_with_context,
    compiler_context::HostContractProfile,
};
use std::io::{self, Write};

fn main() {
    let raw = std::fs::read_to_string("docs/formal/functional/host-v1.hex").unwrap();
    let bytes: Vec<_> = raw
        .trim()
        .as_bytes()
        .chunks_exact(2)
        .map(|x| u8::from_str_radix(std::str::from_utf8(x).unwrap(), 16).unwrap())
        .collect();
    let host = HostContractProfile::decode(&bytes).unwrap();
    assert_eq!(host.canonical_bytes(), bytes);
    let ctx = CompilerContext::with_host_profile(host);
    let mut out = io::stdout().lock();
    for file in [
        "tools/task036_csv_header.sigil",
        "docs/formal/functional/fixtures/comma.sigil",
    ] {
        let text = std::fs::read_to_string(file).unwrap();
        let compiled =
            compile_named_module_with_context(file, text, CompileOptions::default(), &ctx)
                .expect("the reviewed file reader must compile");
        assert!(compiled.capability_report.solver_verified);
        assert_eq!(compiled.formal_security_report.model_version, 9);
        assert_eq!(
            compiled.effects_required,
            ["Alloc", "FFI", "FsIO", "Unsafe"]
        );
        assert_eq!(compiled.fuel_plan.inserted_sites, 1);
        assert!(!compiled.fuel_plan.is_workload_ceiling);
        let outer = compiled.wasm_outer.unwrap();
        assert_eq!((compiled.wasm_inner.len(), outer.len()), (297, 476));
        out.write_all(&compiled.wasm_inner).unwrap();
        out.write_all(&outer).unwrap();
    }
    out.flush().unwrap();
}
