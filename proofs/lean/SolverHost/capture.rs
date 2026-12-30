//! Capture the stdlib-mediated guest using the installed solver profile.
mod contract;
use contract::SolverContract;
use sigil_abi::host_contract::HostContractProfile;
use sigil_compiler::{CompileOptions, CompilerContext, compile_named_module_with_context};
use std::io::{self, Write};

fn main() {
    let host = sigil_runtime::ephemeral_host_profile();
    let profile = host.canonical_bytes();
    let spec = host.solver_v1().unwrap();
    let bytes = spec.canonical_bytes();
    assert!(
        host.check_required_fingerprint(&spec.fingerprint())
            .is_err()
    );
    assert!(spec.solver_v1().is_err());
    assert_eq!(
        HostContractProfile::decode(bytes)
            .unwrap()
            .canonical_bytes(),
        bytes
    );
    let ctx = CompilerContext::with_host_profile(HostContractProfile::decode(profile).unwrap());
    let mut out = io::stdout().lock();
    let tool = include_str!("query.sigil");
    let compile = |source: &str| {
        compile_named_module_with_context(
            "proofs/lean/SolverHost/query.sigil",
            format!("{}\n{}", include_str!("z3.sigil"), source),
            CompileOptions::default(),
            &ctx,
        )
    };
    for omit in ["Z3Solve, ", "FFI, ", ", Unsafe"] {
        let bad = tool.replace(omit, "");
        let err = compile(&bad).expect_err("required effect is missing");
        assert!(
            err.diagnostics()
                .iter()
                .any(|d| d.code().as_str() == "E001")
        );
    }
    let guest = compile(tool).unwrap();
    assert!(guest.capability_report.solver_verified);
    assert_eq!(guest.formal_security_report.model_version, 9);
    assert_eq!(guest.effects_required, ["FFI", "Unsafe", "Z3Solve"]);
    assert_eq!(guest.fuel_plan.inserted_sites, 1);
    assert_eq!(guest.fuel_plan.recommended_budget, 136);
    assert!(guest.fuel_plan.is_workload_ceiling);
    let outer = guest.wasm_outer.unwrap();
    assert_eq!((guest.wasm_inner.len(), outer.len()), (297, 280));
    out.write_all(&guest.wasm_inner).unwrap();
    out.write_all(&outer).unwrap();
    out.write_all(bytes).unwrap();
    exercise(&outer, &mut out);
    out.flush().unwrap();
}

fn exercise(guest: &[u8], out: &mut impl Write) {
    use sigil_runtime::{IoGrants, ToolError, Z3Grant, execute_ephemeral};
    let mut queries = vec![
        vec![],
        vec![0xff],
        b"(assert true)\0".to_vec(),
        b"(declare-const v0 Bool)".to_vec(),
        b"(assert true)".to_vec(),
        b"(assert false)".to_vec(),
        b"(declare-const v0 Bool)\n(assert (or false v0 ))(assert (or false (not v0)))".to_vec(),
        b"(declare-const v0 Bool)(declare-const v1 Bool)\n(assert (or false v0  (not v1)))"
            .to_vec(),
    ];
    for n in [1048575, 1048576, 1048577] {
        let mut q = b"(assert true)".to_vec();
        q.resize(n, 32);
        queries.push(q);
    }
    for (index, q) in queries.iter().enumerate() {
        for count in [0, 1, 256, 257] {
            let grants = IoGrants {
                z3: vec![Z3Grant::Solve; count],
                ..Default::default()
            };
            for fuel in [0, 1, 136] {
                let result = execute_ephemeral(guest, q, fuel, &grants);
                let mut row = vec![index as i64, count as i64, fuel as i64];
                match result {
                    Err(ToolError::Trapped { message }) if count > 256 => {
                        assert_eq!(message, grants.validate().unwrap_err().to_string());
                        row.push(-1);
                    }
                    Err(ToolError::FuelExhausted { consumed }) => {
                        assert_eq!(consumed, 0);
                        row.push(-2);
                    }
                    Err(ToolError::Trapped { message }) => row.push(match message.as_str() {
                        "tool returned error (400)" => -400,
                        "tool returned error (403)" => -403,
                        "tool returned error (413)" => -413,
                        _ => panic!("{message}"),
                    }),
                    Ok(value) => {
                        assert_eq!(value.fuel_consumed, 1);
                        row.push(value.output.len() as i64);
                        row.extend(value.output.into_iter().map(i64::from));
                    }
                    other => panic!("{other:?}"),
                }
                writeln!(out, "{row:?}").unwrap();
            }
        }
    }
}
