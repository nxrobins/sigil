//! Capture only the three fixed guests using the installed solver profile.
mod contract;
use contract::SourcesContract;
use sigil_abi::host_contract::HostContractProfile;
use sigil_compiler::{CompileOptions, CompilerContext, compile_named_module_with_context};
use std::io::{self, Write};

fn main() {
    let host = sigil_runtime::ephemeral_host_profile();
    let profile = host.canonical_bytes();
    let hex: String = profile.iter().map(|b| format!("{b:02x}")).collect();
    assert_eq!(hex, include_str!("host-v1.hex").trim());
    let spec = host.sources_v1().unwrap();
    let bytes = spec.canonical_bytes();
    assert!(
        host.check_required_fingerprint(&spec.fingerprint())
            .is_err()
    );
    assert!(spec.sources_v1().is_err());
    assert_eq!(
        HostContractProfile::decode(bytes)
            .unwrap()
            .canonical_bytes(),
        bytes
    );
    let ctx = CompilerContext::with_host_profile(HostContractProfile::decode(profile).unwrap());
    let mut out = io::stdout().lock();
    for (name, source, size) in [
        ("clock", include_str!("clock.sigil"), 719),
        ("draw", include_str!("draw.sigil"), 241),
        ("next", include_str!("next.sigil"), 255),
    ] {
        let guest = compile_named_module_with_context(
            format!("proofs/lean/HostSources/{name}.sigil"),
            source,
            CompileOptions::default(),
            &ctx,
        )
        .unwrap();
        assert!(guest.capability_report.solver_verified);
        assert_eq!(guest.formal_security_report.model_version, 9);
        assert_eq!(guest.effects_required, ["Alloc", "FFI", "Unsafe"]);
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
