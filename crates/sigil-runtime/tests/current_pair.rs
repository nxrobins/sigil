//! Execute only freshly compiled, grantless parser fixtures. These observations
//! do not admit either guest or extend the historical Wasm proof.
#![cfg(feature = "functional-pilot")]
#![forbid(unsafe_code)]

use sha2::{Digest, Sha256};
use sigil_compiler::{CompilerContext, compile_named_module_with_context, tool_entry_capabilities};
use sigil_runtime::{IoGrants, ToolError, ephemeral_host_profile, execute_ephemeral};

const SOURCE: &str = include_str!("../../../proofs/lean/Fallible/pair.sigil");

fn inputs() -> Vec<Vec<u8>> {
    let alphabet = [0, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 255];
    let mut cases = vec![vec![]];
    for a in alphabet {
        cases.push(vec![a]);
        for b in alphabet {
            cases.push(vec![a, b]);
        }
    }
    for prefix in [b"52", b"/2", b"5:"] {
        let mut data = prefix.to_vec();
        data.resize(4096, 255);
        cases.push(data);
    }
    cases
}

fn expected(input: &[u8]) -> (u64, Vec<u8>) {
    match input {
        [a, b, ..] if a.is_ascii_digit() && b.is_ascii_digit() => {
            (7, vec![(a - b'0') * 10 + (b - b'0')])
        }
        [a, _, ..] if a.is_ascii_digit() => (5, vec![]),
        [_, _, ..] => (3, vec![]),
        _ => (0, vec![]),
    }
}

#[test]
fn current_pair_matches_decimal_contract_in_both_orders() {
    let context = CompilerContext::with_host_profile(ephemeral_host_profile());
    let grants = IoGrants::none();
    let cases = inputs();
    println!(
        "compiler {}",
        sigil_compiler::package::compiler_identity_hash()
    );
    for label in ["tool.sigil", "<inline>"] {
        let c = compile_named_module_with_context(label, SOURCE, Default::default(), &context)
            .expect("the checked parser source must compile");
        assert!(c.capability_report.solver_verified && c.wasm_outer.is_none());
        assert_eq!(c.formal_security_report.model_version, 9);
        assert_eq!(c.effects_required, ["Alloc"]);
        assert!(matches!(tool_entry_capabilities(&c), Ok(Some(caps)) if caps.is_empty()));
        let mut refusals = 0;
        for input in &cases {
            let (cost, output) = expected(input);
            let result = execute_ephemeral(&c.wasm_inner, input, cost, &grants).unwrap();
            assert_eq!(result.output, output, "{label} input {input:?}");
            assert_eq!(result.fuel_consumed, cost);
            if let Some(budget) = cost.checked_sub(1) {
                assert!(matches!(
                    execute_ephemeral(&c.wasm_inner, input, budget, &grants),
                    Err(ToolError::FuelExhausted { consumed }) if consumed == budget
                ));
                refusals += 1;
            }
        }
        assert_eq!((cases.len(), refusals), (214, 199));
        println!(
            "parser {label} {} {:x} {} {refusals}",
            c.formal_security_report.csir_fingerprint,
            Sha256::digest(&c.wasm_inner),
            cases.len()
        );
    }
}
