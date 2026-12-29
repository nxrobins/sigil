//! Capture only the two fixed digest guests using the installed solver profile.
mod contract;
use contract::DigestContract;
use sigil_abi::host_contract::HostContractProfile;
use sigil_compiler::{CompileOptions, CompilerContext, compile_named_module_with_context};
use std::io::{self, Write};

fn main() {
    let host = sigil_runtime::ephemeral_host_profile();
    let profile = host.canonical_bytes();
    let spec = host.digest_v1().unwrap();
    let bytes = spec.canonical_bytes();
    assert!(
        host.check_required_fingerprint(&spec.fingerprint())
            .is_err()
    );
    assert!(spec.digest_v1().is_err());
    assert_eq!(
        HostContractProfile::decode(bytes)
            .unwrap()
            .canonical_bytes(),
        bytes
    );
    let ctx = CompilerContext::with_host_profile(HostContractProfile::decode(profile).unwrap());
    let mut out = io::stdout().lock();
    let mut rows = Vec::new();
    for (index, name, source) in [
        (0, "sha256", include_str!("sha256.sigil")),
        (1, "sha512", include_str!("sha512.sigil")),
    ] {
        let guest = compile_named_module_with_context(
            format!("proofs/lean/DigestHost/{name}.sigil"),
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
        assert_eq!((guest.wasm_inner.len(), outer.len()), (297, 245));
        out.write_all(&guest.wasm_inner).unwrap();
        out.write_all(&outer).unwrap();
        exercise(index, &outer, &mut rows);
    }
    out.write_all(bytes).unwrap();
    out.write_all(&rows).unwrap();
    out.flush().unwrap();
}

fn exercise(index: usize, guest: &[u8], rows: &mut Vec<u8>) {
    use sigil_runtime::{IoGrants, ToolError, execute_ephemeral};
    for n in [
        0, 1, 2, 3, 7, 31, 32, 54, 55, 56, 57, 63, 64, 65, 110, 111, 112, 113, 127, 128, 129, 255,
        256, 257, 1024, 64512, 65535, 65536, 5242879, 5242880, 5242881,
    ] {
        let data: Vec<u8> = if n == 3 {
            b"abc".to_vec()
        } else {
            (0..n).map(|i| ((i * 37 + 11) % 256) as u8).collect()
        };
        let mut result = vec![index, n];
        match execute_ephemeral(guest, &data, 1_000_000, &IoGrants::none()) {
            Ok(v) => {
                assert!(n <= 5242880);
                assert_eq!(v.output.len(), 32 * (index + 1));
                result.extend(v.output.into_iter().map(usize::from));
            }
            Err(ToolError::Trapped { message }) => {
                assert_eq!(n, 5242881);
                assert_eq!(message, "tool returned error (413)");
            }
            other => panic!("unexpected {other:?}"),
        }
        writeln!(rows, "{result:?}").unwrap();
    }
}
