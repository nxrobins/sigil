//! DBC-1b (the design-by-contract spec's §8): a build without the `solver` feature (the stock
//! `sigil`, `sigil-mcp`, `sigil-serve` and `sigil-corpus`, and this gating lane) decides every
//! refinement contract the solver build decides, natively, with the same codes. Read from the
//! `z3_corpus` headers: every `expect-error` fixture is refused with exactly its declared set and
//! every `expect-ok` fixture compiles, with one documented substitution: this build has no Z3 for
//! capability flow, so a fixture declaring C003 is refused with I013, the linked Lean CSIR
//! verifier's code, instead. Until DBC-1b this file pinned the boundary the other way
//! (`known_gap_solver_off_build_does_not_decide_refinement_contracts`: ten violating fixtures
//! accepted, three valid ones refused with T215), SR-038, now Closed. Written to fail when the
//! boundary moves either way; `docs/RESIDUAL_RISKS.md` (SR-038) and `docs/SOUNDNESS_MATRIX.md`
//! SND-REFINE-001 move with it. In the `solver` lane this file is empty: `z3_corpus.rs` checks
//! every header there. SC-P4: a copied violating fixture with its violation deleted is shown to
//! fail the comparison.

#![cfg(not(feature = "solver"))]

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use sigil_test_utils::pipeline::compile_module_codes;

/// What a fixture's leading comment block declares.
enum Declared {
    /// `// expect-ok`.
    Valid,
    /// `// expect-error: A, B`, as an exact code set.
    Violation(BTreeSet<String>),
    /// `// expect-shape: ...`: a proof-shape fixture, no accept/refuse verdict to compare.
    Shape,
}

fn declared(source: &str) -> Option<Declared> {
    for line in source.lines() {
        let line = line.trim();
        if let Some(codes) = line.strip_prefix("// expect-error:") {
            return Some(Declared::Violation(
                codes
                    .split(',')
                    .map(|code| code.trim().to_string())
                    .filter(|code| !code.is_empty())
                    .collect(),
            ));
        }
        if line.starts_with("// expect-ok") {
            return Some(Declared::Valid);
        }
        if line.starts_with("// expect-shape") {
            return Some(Declared::Shape);
        }
        if !line.starts_with("//") && !line.is_empty() {
            return None;
        }
    }
    None
}

/// The one verdict this build reaches differently from the solver build, by design: capability
/// flow has no Z3 here, so the linked Lean CSIR verifier refuses with I013 where the solver build
/// refuses with C003. Both are refusals. Pinned as the only entry; a second difference is a
/// finding, not a table extension.
const SOLVER_OFF_SUBSTITUTION: [(&str, &str); 1] = [("C003", "I013")];

/// What this build must report for a fixture: its declared set with the substitution applied.
fn expected_here(declared_codes: &BTreeSet<String>) -> BTreeSet<String> {
    declared_codes
        .iter()
        .map(|code| {
            SOLVER_OFF_SUBSTITUTION
                .iter()
                .find(|(from, _)| from == code)
                .map_or(code.clone(), |(_, to)| (*to).to_string())
        })
        .collect()
}

/// The comparison the test and its anti-stub share: `None` when the build's verdict is the
/// declared one, else the mismatch spelled out.
fn mismatch(name: &str, declared: &Declared, observed: &BTreeSet<String>) -> Option<String> {
    match declared {
        Declared::Shape => None,
        Declared::Valid => (!observed.is_empty())
            .then(|| format!("{name}: declared valid, refused with {observed:?}")),
        Declared::Violation(codes) => {
            let expected = expected_here(codes);
            (observed != &expected).then(|| {
                format!("{name}: declared {codes:?} (expected here {expected:?}), got {observed:?}")
            })
        }
    }
}

fn corpus_dir() -> std::path::PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/z3_corpus")
}

fn fixtures() -> Vec<(String, String)> {
    let corpus = corpus_dir();
    let mut entries = std::fs::read_dir(&corpus)
        .unwrap_or_else(|error| panic!("{} is readable: {error}", corpus.display()))
        .map(|entry| entry.expect("a corpus entry is readable").path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "sigil"))
        .collect::<Vec<_>>();
    entries.sort();
    entries
        .into_iter()
        .map(|path| {
            let name = path
                .file_stem()
                .and_then(|stem| stem.to_str())
                .expect("a corpus file name is UTF-8")
                .to_string();
            let source = std::fs::read_to_string(&path)
                .unwrap_or_else(|error| panic!("{name} is readable: {error}"));
            (name, source)
        })
        .collect()
}

#[test]
fn dbc1_solver_off_decides_z3_corpus_refinements() {
    let mut mismatches = Vec::new();
    let mut substituted = BTreeMap::<String, BTreeSet<String>>::new();
    let mut compared = 0;
    for (name, source) in fixtures() {
        let Some(expectation) = declared(&source) else {
            panic!("{name}: no `// expect-ok`, `// expect-error:` or `// expect-shape:` header");
        };
        let observed: BTreeSet<String> = compile_module_codes(&source).into_iter().collect();
        if let Declared::Violation(codes) = &expectation
            && expected_here(codes) != *codes
        {
            substituted.insert(name.clone(), codes.clone());
        }
        if let Some(problem) = mismatch(&name, &expectation, &observed) {
            mismatches.push(problem);
        }
        compared += 1;
    }
    assert!(
        compared >= 100,
        "compared only {compared} z3_corpus fixtures; the corpus moved or the walk broke"
    );
    assert!(
        mismatches.is_empty(),
        "this build's refinement verdicts differ from the corpus headers:\n{}",
        mismatches.join("\n")
    );
    // The substitution covers exactly the capability-flow fixtures, measured and pinned.
    assert_eq!(
        substituted.len(),
        13,
        "the fixtures refused through the C003 -> I013 substitution moved: {substituted:?}"
    );
    assert!(
        substituted
            .values()
            .all(|codes| codes == &BTreeSet::from(["C003".to_string()])),
        "a substituted fixture declares more than C003: {substituted:?}"
    );
}

/// The comparison must see a violating fixture that this build accepts: delete the marked
/// violation from a copy of a refused fixture, so the copy compiles, and the header it still
/// carries disagrees with the empty verdict.
#[test]
fn anti_stub_a_violating_fixture_whose_violation_is_deleted_fails_the_comparison() {
    let (name, source) = fixtures()
        .into_iter()
        .find(|(name, _)| name == "26_refinement_fail")
        .expect("the corpus keeps fixture 26");
    let Some(expectation @ Declared::Violation(_)) = declared(&source) else {
        panic!("{name} declares a violation");
    };
    let observed: BTreeSet<String> = compile_module_codes(&source).into_iter().collect();
    assert_eq!(
        mismatch(&name, &expectation, &observed),
        None,
        "the fixture itself agrees"
    );

    let mutated: String = source
        .lines()
        .filter(|line| !line.contains("// MUTATION_SITE"))
        .map(|line| format!("{line}\n"))
        .collect();
    assert_ne!(mutated, source, "the fixture carries a mutation site");
    let accepted: BTreeSet<String> = compile_module_codes(&mutated).into_iter().collect();
    assert!(
        accepted.is_empty(),
        "the mutated copy compiles cleanly: {accepted:?}"
    );
    assert!(
        mismatch(&name, &expectation, &accepted).is_some(),
        "the comparison must report a declared violation this build accepts"
    );
}
