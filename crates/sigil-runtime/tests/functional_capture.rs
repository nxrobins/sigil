//! Replay the entire M0 sample with capture both off and on at the same revision.
use sigil_compiler::{CompilerContext, compile_named_module_with_context, functional};
use sigil_runtime::ephemeral_host_profile;
use std::{fs, path::Path};

#[test]
fn observation_preserves_m0_decisions_diagnostics_and_both_modules() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let ephemeral = CompilerContext::with_host_profile(ephemeral_host_profile());
    if cfg!(feature = "solver") {
        let hex = include_str!("../../../docs/formal/functional/host-v1.hex").trim();
        let bytes: Vec<_> = (0..hex.len())
            .step_by(2)
            .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap())
            .collect();
        assert_eq!(
            ephemeral.canonical_host_profile_bytes(),
            Some(bytes.as_slice())
        );
    }
    let contexts = [CompilerContext::default(), ephemeral];
    let mut total = 0;
    for folder in [
        "tools",
        "tests/compile",
        "tests/reject",
        "tests/attack",
        "docs/formal/functional/fixtures",
    ] {
        for entry in fs::read_dir(root.join(folder)).unwrap() {
            let path = entry.unwrap().path();
            if path.extension().is_none_or(|x| x != "sigil") {
                continue;
            }
            let src = fs::read_to_string(&path).unwrap();
            let name = path.strip_prefix(&root).unwrap().to_str().unwrap();
            for ctx in &contexts {
                let original =
                    compile_named_module_with_context(name, &src, Default::default(), ctx);
                let captured = functional::observe(name, &src, ctx);
                match (original, captured) {
                    (Ok(a), Ok(b)) => {
                        let b = b.compilation();
                        assert_eq!(a.wasm_inner, b.wasm_inner, "inner {name}");
                        assert_eq!(a.wasm_outer, b.wasm_outer, "outer {name}");
                        assert_eq!(a.warnings, b.warnings, "warnings {name}");
                        assert_eq!(
                            a.formal_security_report, b.formal_security_report,
                            "v9 {name}"
                        );
                        assert_eq!(
                            a.capability_report.solver_verified,
                            b.capability_report.solver_verified
                        );
                        assert_eq!(a.effects_required, b.effects_required);
                        assert_eq!(a.air, b.air);
                        assert_eq!(a.fuel_budget, b.fuel_budget);
                    }
                    (Err(a), Err(b)) => assert_eq!(a.diagnostics(), b.diagnostics(), "{name}"),
                    _ => panic!("changed compiler decision for {name}"),
                }
                total += 1;
            }
        }
    }
    assert_eq!(total, 568);
}
