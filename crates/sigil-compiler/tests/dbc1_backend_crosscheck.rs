//! DBC1-3 (the design-by-contract spec): a solver build runs the native decider beside Z3 on
//! every refinement obligation, and a disagreement is I014, an internal error that refuses the
//! program (fail closed) beside Z3's own verdict and diagnostic. Z3 stays authoritative for the
//! text. SC-P4: the differential is shown to fire through the orchestrator's test hook, which
//! inverts the native verdict for the calling thread; without the hook, no program here carries
//! I014, and `z3_corpus` asserts exact code sets for every fixture, so a spurious I014 anywhere in
//! the corpus would fail there.

#![cfg(feature = "solver")]

use std::collections::BTreeSet;

use sigil_compiler::type_check_v2::plant_refinement_backend_disagreement_for_test as plant;
use sigil_test_utils::pipeline::compile_tool_codes;

/// A tool with a refined record, a refined return and a refined callee, whose entry runs `body`.
fn tool(body: &str) -> String {
    format!(
        "module tool;\nrecord Index {{ value: i64 }} where value > 100\n\
         fn need_big(x: i64) where x > 100 -> i64 {{\n    return x;\n}}\n\
         fn big() -> i64 where @ > 150 {{\n    return 500;\n}}\n\
         fn mid() -> i64 where @ > 50 {{\n    return 500;\n}}\n\
         pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 ! {{ Alloc }} {{\n    {body}\n}}\n"
    )
}

fn codes(body: &str) -> BTreeSet<String> {
    compile_tool_codes(&tool(body)).into_iter().collect()
}

fn set(codes: &[&str]) -> BTreeSet<String> {
    codes.iter().map(|c| c.to_string()).collect()
}

/// One obligation of each shape the differential compares, with the verdict Z3 reaches:
/// a literal that fits, a literal that does not, a construction-site subsumption that holds
/// (`> 150` implies `> 100`), one that does not (`> 50`), and a call-site subsumption that holds.
const FORMS: [(&str, &str, &[&str]); 5] = [
    (
        "literal fits",
        "let i: Index = Index { value: 200 }; return i.value;",
        &[],
    ),
    (
        "literal refuted",
        "let i: Index = Index { value: 5 }; return i.value;",
        &["T210"],
    ),
    (
        "construction subsumption holds",
        "let i: Index = Index { value: big() }; return i.value;",
        &[],
    ),
    (
        "construction subsumption refuted",
        "let i: Index = Index { value: mid() }; return i.value;",
        &["T215"],
    ),
    (
        "call-site subsumption holds",
        "return need_big(big());",
        &[],
    ),
];

/// Resets the hook when a test body panics, so a failing assertion cannot leak the plant into
/// another test on the same thread.
struct Planted;

impl Drop for Planted {
    fn drop(&mut self) {
        plant(false);
    }
}

#[test]
fn without_the_hook_z3s_verdict_stands_alone() {
    for (form, body, expected) in FORMS {
        assert_eq!(codes(body), set(expected), "{form}");
    }
}

#[test]
fn anti_stub_a_planted_native_disagreement_is_i014_beside_z3s_verdict() {
    let _reset = Planted;
    plant(true);
    for (form, body, expected) in FORMS {
        let mut want = set(expected);
        want.insert("I014".to_string());
        assert_eq!(
            codes(body),
            want,
            "{form}: an inverted native verdict must be reported as I014 beside Z3's verdict"
        );
    }
    plant(false);
    assert_eq!(codes(FORMS[0].1), set(&[]), "the hook is off again");
}
