//! Capture only the four fixed guests using the installed solver profile.
mod contract;
use contract::HttpContract;
use sigil_abi::host_contract::HostContractProfile;
use sigil_compiler::{CompileOptions, CompilerContext, compile_named_module_with_context};
use std::io::{self, Write};

fn main() {
    let host = sigil_runtime::ephemeral_host_profile();
    let profile = host.canonical_bytes();
    let hex: String = profile.iter().map(|b| format!("{b:02x}")).collect();
    assert_eq!(hex, include_str!("host-v1.hex").trim());
    let spec = host.http_v1().unwrap();
    let bytes = spec.canonical_bytes();
    assert!(
        host.check_required_fingerprint(&spec.fingerprint())
            .is_err()
    );
    assert!(spec.http_v1().is_err());
    assert_eq!(
        HostContractProfile::decode(bytes)
            .unwrap()
            .canonical_bytes(),
        bytes
    );
    let ctx = CompilerContext::with_host_profile(HostContractProfile::decode(profile).unwrap());
    let mut out = io::stdout().lock();
    for (name, source, size) in [
        ("get", include_str!("get.sigil"), 240),
        ("post", include_str!("post.sigil"), 283),
        ("hdrs", include_str!("hdrs.sigil"), 315),
        ("secret", include_str!("secret.sigil"), 317),
    ] {
        let guest = compile_named_module_with_context(
            format!("proofs/lean/HttpHost/{name}.sigil"),
            source,
            CompileOptions::default(),
            &ctx,
        )
        .unwrap();
        assert!(guest.capability_report.solver_verified);
        assert_eq!(guest.formal_security_report.model_version, 9);
        assert_eq!(guest.effects_required, ["Alloc", "FFI", "NetIO", "Unsafe"]);
        assert_eq!(guest.fuel_plan.inserted_sites, 0);
        assert_eq!(guest.fuel_plan.recommended_budget, 128);
        assert!(guest.fuel_plan.is_workload_ceiling);
        let outer = guest.wasm_outer.unwrap();
        assert_eq!((guest.wasm_inner.len(), outer.len()), (297, size));
        out.write_all(&guest.wasm_inner).unwrap();
        out.write_all(&outer).unwrap();
    }
    out.write_all(bytes).unwrap();
    out.flush().unwrap();
}
