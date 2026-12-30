//! Taint soundness at control-flow merge points (docs/specs/taint-join-soundness.md).
//!
//! FOUND BY AN INDEPENDENT REVIEW, not by this project's own audit. `taint_check.rs`'s branching
//! arms save and restore only `pc_taint` and run every branch against the same `&mut env`.
//! `TaintEnv` is one flat map per function; assignment to a bare local is a strong-update relabel
//! (`Assign` → `env.bind(name, effective)`, taint_check.rs:202) with NO downgrade check — the label
//! FLOATS. So the last branch analysed wins:
//!
//! ```ignore
//! let mut x: i64 = 0;               // @Public
//! if c { x = s; } else { x = 0; }  // then relabels x @Secret, else relabels it back @Public
//! return x;                        // sees @Public — the secret vanished. ACCEPTED.
//! ```
//!
//! THE MODEL, grounded (taint_check.rs):
//!   * `let x: i64 = <secret>` PINS to the declared label and runs a `can_flow_to` downgrade check
//!     (:168) → T001 AT THE DECLARATION. So `let mut x = s` is the WRONG way to get a secret into a
//!     variable for these tests — it fails before any branch/loop is reached (a false green that
//!     bit the first draft of this file).
//!   * `x = <secret>` (Assign to a bare Local, :202) is a pure relabel, no check — this is how a
//!     variable legitimately comes to hold a secret via flow.
//!   * the sink that SHOULD catch the leak is the return check (:388): "returning @Secret value
//!     from function declared @Public". Every rejection assertion below pins THAT message, so a
//!     program rejected for some other reason (e.g. a declaration downgrade) does not count as a
//!     pass — the test is tied to the join hazard, not to rejection-in-general.
//!
//! THE LOOP HAZARD RUNS THE OTHER WAY. `x = secret; while c { x = 0; }` — the body may run ZERO
//! times, so `x` can still be @Secret at the return; the buggy analysis sees the body's `x = 0` and
//! reports @Public. A loop must join the body result with the zero-iteration (pre-loop) state.

use sigil_compiler::CompileError;
use sigil_compiler::compile_named_module;

/// The distinctive fragment of the return-sink T001 message (taint_check.rs:392). Pinning this,
/// rather than the bare code "T001", ties every assertion below to the sink we mean — a leak caught
/// at a `let` downgrade or anywhere else carries a different message and does NOT satisfy it.
const RETURN_SINK_MSG: &str = "returning @Secret value from function declared @Public";

fn err_debug(e: &CompileError) -> String {
    format!("{e:?}")
}

/// A program that leaks a secret on ONE control-flow path MUST be rejected at the return sink.
/// Before the fix this panics "SOUNDNESS HOLE" because the program compiles (the leak is lost at
/// the merge). After the fix it is rejected with the return-sink message.
fn assert_leak_rejected(name: &str, source: &str, why: &str) {
    match compile_named_module(name, source) {
        Ok(_) => panic!("SOUNDNESS HOLE: {why}\n--- source ---\n{source}"),
        Err(e) => {
            let d = err_debug(&e);
            assert!(
                d.contains(RETURN_SINK_MSG),
                "rejected, but NOT at the return sink — the test is not measuring the join \
                 hazard.\nwanted a message containing: {RETURN_SINK_MSG:?}\ngot: {d}\n\
                 --- source ---\n{source}"
            );
        }
    }
}

fn assert_compiles(name: &str, source: &str, why: &str) {
    if let Err(e) = compile_named_module(name, source) {
        panic!(
            "{why}\ngot rejection: {}\n--- source ---\n{source}",
            err_debug(&e)
        );
    }
}

// ── If: the merge must be a LUB, not "last branch wins" ──────────────────────────────────────

/// TRUE RED. `x` is relabelled @Secret in the then-branch (a float, not a downgrade); the else
/// branch relabels it back @Public, and because both run against one env the return sees @Public.
#[test]
fn if_else_secret_on_then_path_is_rejected() {
    assert_leak_rejected(
        "join_then.sigil",
        r#"module sigil;
fn leak(s: i64 @Secret, c: bool) -> i64 {
    let mut x: i64 = 0;
    if c {
        x = s;
    } else {
        x = 0;
    }
    return x;
}
"#,
        "a @Secret assigned on the THEN path reaches a @Public return; the else branch overwrote \
         the shared binding",
    );
}

/// STAYS-REJECTED guard. The else branch runs last, so this leak is caught even by the buggy
/// analysis. It guards against a "fix" that merely swaps WHICH path is lost.
#[test]
fn if_else_secret_on_else_path_stays_rejected() {
    assert_leak_rejected(
        "join_else.sigil",
        r#"module sigil;
fn leak(s: i64 @Secret, c: bool) -> i64 {
    let mut x: i64 = 0;
    if c {
        x = 0;
    } else {
        x = s;
    }
    return x;
}
"#,
        "a @Secret assigned on the ELSE path reaches a @Public return",
    );
}

// ── Match: the same defect across arms ───────────────────────────────────────────────────────

/// TRUE RED. Arms share one env; the last arm (`Choice::B`) relabels `x` @Public, so a @Secret
/// bound in the first arm is lost at the merge. Uses the QUALIFIED nullary form — a bare `A` parses
/// as a catch-all binder (T080), a fixture bug rather than the hazard under test.
#[test]
fn match_arm_secret_is_rejected() {
    assert_leak_rejected(
        "join_match.sigil",
        r#"module sigil;
enum Choice { A, B }
fn leak(s: i64 @Secret, ch: Choice) -> i64 {
    let mut x: i64 = 0;
    match ch {
        Choice::A => { x = s; },
        Choice::B => { x = 0; },
    }
    return x;
}
"#,
        "a @Secret assigned in the first match arm is overwritten by the last arm at the merge",
    );
}

// ── Loops: the ZERO-ITERATION path is the unsound one ────────────────────────────────────────
//
// The secret enters `x` by FLOW (`x = s`, a relabel), never by declaration — a `let mut x = s`
// would be rejected at the declaration and never exercise the loop join at all.

/// TRUE RED. `x` is @Secret before the loop; the body relabels it @Public. At zero iterations `x`
/// is still @Secret at runtime, so the merge must join body-result with the pre-loop state.
#[test]
fn while_zero_iteration_path_preserves_secret() {
    assert_leak_rejected(
        "join_while.sigil",
        r#"module sigil;
fn leak(s: i64 @Secret, c: bool) -> i64 {
    let mut x: i64 = 0;
    x = s;
    while c {
        x = 0;
    }
    return x;
}
"#,
        "the `while` body may run ZERO times, so `x` can still be @Secret at the return",
    );
}

/// TRUE RED. The `for` range may be empty — same zero-iteration hazard.
#[test]
fn for_range_zero_iteration_path_preserves_secret() {
    assert_leak_rejected(
        "join_for.sigil",
        r#"module sigil;
fn leak(s: i64 @Secret, n: i64) -> i64 {
    let mut x: i64 = 0;
    x = s;
    for i in 0..n {
        x = 0;
    }
    return x;
}
"#,
        "a `for` range may be empty, so `x` can still be @Secret at the return",
    );
}

/// TRUE RED. `for x in arr` — an empty array runs the body zero times, the SAME zero-iteration
/// hazard as the range form. A distinct construct (SC-T4 wants a test per construct), so a future
/// walker edit that drops the `ForIn` arm fails by name.
#[test]
fn for_in_zero_iteration_path_preserves_secret() {
    assert_leak_rejected(
        "join_forin.sigil",
        r#"module sigil;
fn leak(s: i64 @Secret, arr: [i64; 4]) -> i64 {
    let mut x: i64 = 0;
    x = s;
    for v in arr {
        x = 0;
    }
    return x;
}
"#,
        "a `for..in` over an array may be empty, so `x` can still be @Secret at the return",
    );
}

/// TRUE RED — SECOND-ORDER flow. A one-pass loop join would miss this: after iteration 1 `x` holds
/// `y`'s (public) taint and `y` becomes @Secret; only a SECOND pass propagates the secret into `x`.
/// The fixpoint (not a single body pass) is what makes this sound.
#[test]
fn while_second_order_flow_is_rejected() {
    assert_leak_rejected(
        "join_while_2nd.sigil",
        r#"module sigil;
fn leak(s: i64 @Secret, c: bool) -> i64 {
    let mut x: i64 = 0;
    let mut y: i64 = 0;
    while c {
        x = y;
        y = s;
    }
    return x;
}
"#,
        "second-order loop flow: x picks up y's secret only on the 2nd iteration; the fixpoint must catch it",
    );
}

// ── Controls: safe programs must still COMPILE ───────────────────────────────────────────────
//
// Without these, "reject everything" passes every test above. A fix that also rejects safe
// programs is a different bug.

#[test]
fn public_only_branches_still_compile() {
    assert_compiles(
        "join_public.sigil",
        r#"module sigil;
fn safe(a: i64, b: i64, c: bool) -> i64 {
    let mut x: i64 = 0;
    if c {
        x = a;
    } else {
        x = b;
    }
    return x;
}
"#,
        "a program with no @Secret anywhere must still compile after the join fix",
    );
}

/// A @Secret flowing to a @Secret return is sound and must still compile — guards against a fix
/// that over-taints and rejects safe programs.
#[test]
fn secret_on_both_paths_to_secret_return_compiles() {
    assert_compiles(
        "join_secret_ok.sigil",
        r#"module sigil;
fn ok(s: i64 @Secret, c: bool) -> i64 @Secret {
    let mut x: i64 @Secret = s;
    if c {
        x = s;
    } else {
        x = s;
    }
    return x;
}
"#,
        "a @Secret flowing to a @Secret return is sound and must compile",
    );
}

/// EXHAUSTIVE match where EVERY arm lowers `x` to @Public → `x` is @Public at the merge and the
/// program must COMPILE. This is the case a `pre`-fall-through branch would wrongly over-taint;
/// merging arms-only (backed by exhaustiveness, T087) is what keeps it accepted.
#[test]
fn match_all_arms_public_compiles() {
    assert_compiles(
        "join_match_ok.sigil",
        r#"module sigil;
enum Choice { A, B }
fn ok(s: i64 @Secret, ch: Choice) -> i64 {
    let mut x: i64 = 0;
    x = s;
    match ch {
        Choice::A => { x = 0; },
        Choice::B => { x = 0; },
    }
    return x;
}
"#,
        "every match arm lowers x to @Public, so x is @Public at the merge — must compile",
    );
}

/// A `while` whose body only ever holds @Public values must still compile — guards against a loop
/// fixpoint that spuriously over-taints.
#[test]
fn while_public_body_compiles() {
    assert_compiles(
        "join_while_ok.sigil",
        r#"module sigil;
fn ok(a: i64, c: bool) -> i64 {
    let mut x: i64 = 0;
    while c {
        x = a;
    }
    return x;
}
"#,
        "a while loop with no @Secret anywhere must compile after the loop-join fix",
    );
}

// ── Property-based: the If join IS the lub (SC-T1, spec P1) ───────────────────────────────────
//
// The join must be exactly the least-upper-bound of the branch taints — no more, no less. For
// labels a, b drawn from the taint lattice, the two-branch program
//   `if c { x = <a> } else { x = <b> }; return x`
// must have the SAME accept/reject verdict as the straight-line `x = <lub(a,b)>; return x`. This is
// stronger than the example-based tests above: it quantifies over the lattice rather than checking
// one point, and it fails both for UNDER-tainting (the original bug: else wins, so (Secret,Public)
// was wrongly accepted) and for OVER-tainting (a "fix" that rejects (Public,Public)).
mod props {
    use super::*;
    use proptest::prelude::*;

    /// Source expression producing a value at taint level `k` (0=Public, 1=Internal, 2=Secret).
    /// `i` and `s` are params of the harness functions below.
    fn src(k: usize) -> &'static str {
        match k {
            0 => "0",
            1 => "i",
            _ => "s",
        }
    }

    proptest! {
        #[test]
        fn if_join_equals_lub(a in 0usize..3, b in 0usize..3) {
            let two = format!(
                "module sigil;
                 fn f(i: i64 @Internal, s: i64 @Secret, c: bool) -> i64 {{
                     let mut x: i64 = 0;
                     if c {{ x = {}; }} else {{ x = {}; }}
                     return x;
                 }}
",
                src(a), src(b)
            );
            let lub = a.max(b);
            let straight = format!(
                "module sigil;
                 fn f(i: i64 @Internal, s: i64 @Secret) -> i64 {{
                     let mut x: i64 = 0;
                     x = {};
                     return x;
                 }}
",
                src(lub)
            );
            let two_ok = compile_named_module("p_two.sigil", &two).is_ok();
            let straight_ok = compile_named_module("p_straight.sigil", &straight).is_ok();
            prop_assert_eq!(
                two_ok, straight_ok,
                "if-join verdict must equal its lub's: a={} b={} lub={}", a, b, lub
            );
            // And the ground truth: accepted iff the merged taint is @Public (index 0), because a
            // @Public return sink accepts only @Public.
            prop_assert_eq!(
                two_ok, lub == 0,
                "accepted iff merged taint is @Public: a={} b={} lub={}", a, b, lub
            );
        }

        /// The MATCH join is the lub over arms (SC-T4). For arm taints a, b, the two-arm exhaustive
        /// `match ch { A => x = <a>, B => x = <b> }; return x` must accept iff `lub(a,b)` is @Public
        /// — the same law as `if`, quantified over the lattice. Catches the original last-arm-wins
        /// under-tainting AND any over-tainting fix.
        #[test]
        fn match_join_equals_lub(a in 0usize..3, b in 0usize..3) {
            let prog = format!(
                "module sigil;
                 enum Choice {{ A, B }}
                 fn f(i: i64 @Internal, s: i64 @Secret, ch: Choice) -> i64 {{
                     let mut x: i64 = 0;
                     match ch {{
                         Choice::A => {{ x = {}; }},
                         Choice::B => {{ x = {}; }},
                     }}
                     return x;
                 }}
",
                src(a), src(b)
            );
            let ok = compile_named_module("p_match.sigil", &prog).is_ok();
            let lub = a.max(b);
            prop_assert_eq!(
                ok, lub == 0,
                "match-join accepted iff lub is @Public: a={} b={} lub={}", a, b, lub
            );
        }

        /// The LOOP join preserves the ZERO-ITERATION path (SC-T3). For pre-loop taint p and
        /// body-assigned taint b, `x = <p>; while c {{ x = <b> }}; return x` must accept iff
        /// `lub(p,b)` is @Public: the body may not run (so `x` can be @p) OR may run (so `x` can be
        /// @b). The original bug saw only the body and reported @b, dropping @p when p > b — this
        /// pins that the pre-state is never lowered by the body.
        #[test]
        fn while_join_preserves_pre(p in 0usize..3, b in 0usize..3) {
            let prog = format!(
                "module sigil;
                 fn f(i: i64 @Internal, s: i64 @Secret, c: bool) -> i64 {{
                     let mut x: i64 = 0;
                     x = {};
                     while c {{ x = {}; }}
                     return x;
                 }}
",
                src(p), src(b)
            );
            let ok = compile_named_module("p_while.sigil", &prog).is_ok();
            let lub = p.max(b);
            prop_assert_eq!(
                ok, lub == 0,
                "while-join accepted iff lub(pre,body) is @Public: p={} b={} lub={}", p, b, lub
            );
        }
    }
}

// ── The cost of a loop nest (IR-03, the 2026-11-10 audit) ──────────────────────────────────────
//
// `loop_fixpoint` walked a loop body until its head stabilized, and every loop arm then walked the
// body once more for its diagnostics, so a body nested n loops deep was walked at least 2^n times
// (3^n when each body allocates, since minting a region forced a second pass): the audit measured
// x47 compile time from 12 to 18 nested `while`s. The counted quantity is the number of loop-body
// walks, `taint_check::loop_body_visits`, pinned here exactly rather than in seconds: one walk per
// loop at every depth, for `while`, `for`, and bodies that allocate. The anti-stub: a loop whose
// body changes loop-carried state is walked twice, so the counter counts passes, not loops.
//
// The review of that fix (round 1) found nests it left exponential: every walk of a nested loop
// restarted its fixpoint cold, so wherever a level needed a confirming pass, that pass re-ran the
// whole nest below it. A loop walked again now starts from the head it last converged to, and a
// loop statement entered in an environment it was already walked from replays that walk; each
// review shape is pinned below at its linear count, beside the chain shape that stays quadratic.

fn nested_loops(depth: usize, open: impl Fn(usize) -> String, innermost: &str) -> String {
    let mut body = String::new();
    for level in 0..depth {
        body.push_str(&open(level));
    }
    body.push_str(innermost);
    for _ in 0..depth {
        body.push_str("}\n");
    }
    body
}

fn loop_body_visits_of(source: &str) -> usize {
    sigil_compiler::taint_check::loop_body_visits(&sigil_test_utils::pipeline::typecheck_or_panic(
        source,
    ))
}

#[test]
fn loop_nest_walks_each_body_once_per_level() {
    // Shallow depths first, so the exponential walk this pins against fails fast.
    for depth in [1, 2, 3, 6, 12, 18, 48] {
        let while_nest = format!(
            "module sigil;\nfn f() -> i64 {{\nlet mut i: i64 = 0;\n{}return 0;\n}}\n",
            nested_loops(depth, |_| "while i < 1 {\n".to_owned(), "i = i + 1;\n")
        );
        let for_nest = format!(
            "module sigil;\nfn f() -> i64 {{\n{}return 0;\n}}\n",
            nested_loops(
                depth,
                |level| format!("for k{level} in 0..2 {{\n"),
                "let x: i64 = 1;\n"
            )
        );
        let alloc_nest = format!(
            "module sigil;\nfn f() -> i64 ! {{ Alloc }} {{\nlet mut i: i64 = 0;\n{}return 0;\n}}\n",
            nested_loops(
                depth,
                |level| format!("while i < 1 {{\nlet p{level}: i64 = alloc(8);\n"),
                "i = i + 1;\n"
            )
        );
        for (shape, source) in [
            ("while", while_nest),
            ("for", for_nest),
            ("alloc", alloc_nest),
        ] {
            assert_eq!(
                loop_body_visits_of(&source),
                depth,
                "{shape} nest of depth {depth}: loop-body walks"
            );
        }
    }
}

/// `loop_body_visits` over a nest that needs `Option`, which the bare front end lacks: the
/// ambient `option` module is parsed beside it and the modules merged, as `compile_project` does,
/// and the module's own walks are subtracted.
fn loop_body_visits_with_option_of(source: &str) -> usize {
    fn visits(sources: &[(&str, &str)]) -> usize {
        let mut modules = Vec::new();
        for (id, (name, text)) in sources.iter().enumerate() {
            let file = sigil_compiler::source::SourceFile::new(*name, *text);
            let (program, parse) = sigil_compiler::parser::parse_with_id(
                &file,
                sigil_compiler::span::SourceId(id as u32),
            );
            assert!(parse.is_empty(), "{name} parses: {parse:?}");
            modules.extend(program.modules);
        }
        let resolved =
            sigil_compiler::name_resolution::resolve(&sigil_compiler::ast::Program { modules })
                .expect("the nest resolves");
        let (typed, _, _) = sigil_compiler::type_check::check_with_warnings(
            &resolved,
            &sigil_compiler::compiler::CompileOptions::default(),
        )
        .expect("the nest type-checks");
        sigil_compiler::taint_check::loop_body_visits(&typed)
    }
    use sigil_compiler::ambient_stdlib::{STDLIB_OPTION_PATH, STDLIB_OPTION_SOURCE};
    visits(&[
        (STDLIB_OPTION_PATH, STDLIB_OPTION_SOURCE),
        ("ir03_try.sigil", source),
    ]) - visits(&[(STDLIB_OPTION_PATH, STDLIB_OPTION_SOURCE)])
}

/// The review's nests: each level needs a second pass at its first walk. A secret `return` (or
/// `?`) innermost raises the exits label of every loop around it; a local declared one level up
/// turns secret at the next level; and in the old pin's shape every changed variable is declared
/// before the nest. When each walk of a nested loop restarted its fixpoint cold, every pass of a
/// level re-ran the whole nest below it: 2^(d+1) - 2 walks for the first two shapes, 2^d - 1 for
/// the third (the hub measured `check` at x13.5 to x17.9 from depth 12 to 16) and d(d+3)/2 for
/// the fourth. Warm-started and replayed, each level costs a constant number of walks.
#[test]
fn loop_nests_needing_a_second_pass_at_every_level_stay_linear() {
    // Shallow depths first, so the exponential walk this pins against fails fast.
    for depth in [1, 2, 3, 6, 12, 18, 48] {
        let ret = format!(
            "module sigil;\nfn f(s: bool @Secret, c: bool) -> i64 @Secret {{\n{}return 1;\n}}\n",
            nested_loops(
                depth,
                |_| "while c {\n".to_owned(),
                "if s { return 0; } else { }\n"
            )
        );
        let try_nest = format!(
            "module ir03_try;\nfn f(s: Option<i64> @Secret, c: bool) -> Option<i64> @Secret {{\n{}return Some(1);\n}}\n",
            nested_loops(
                depth,
                |_| "while c {\n".to_owned(),
                "let v: i64 @Secret = s?;\n"
            )
        );
        let local = format!(
            "module sigil;\nfn f(s: i64 @Secret, c: bool) -> i64 @Secret {{\n{}return 0;\n}}\n",
            nested_loops(
                depth,
                |level| {
                    let mut open = "while c {\n".to_owned();
                    if level > 0 {
                        open.push_str(&format!("y{} = s;\n", level - 1));
                    }
                    if level + 1 < depth {
                        open.push_str(&format!("let mut y{level}: i64 = 0;\n"));
                    }
                    open
                },
                ""
            )
        );
        let decls: String = (0..depth)
            .map(|level| format!("let mut x{level}: i64 = 0;\n"))
            .collect();
        let outside = format!(
            "module sigil;\nfn f(s: i64 @Secret, c: bool) -> i64 @Secret {{\n{decls}{}return 0;\n}}\n",
            nested_loops(depth, |level| format!("while c {{\nx{level} = s;\n"), "")
        );
        for (shape, visits, expected) in [
            (
                "a secret `return` innermost",
                loop_body_visits_of(&ret),
                3 * depth - 1,
            ),
            (
                "a secret `?` innermost",
                loop_body_visits_with_option_of(&try_nest),
                3 * depth - 1,
            ),
            (
                "a local declared one level up",
                loop_body_visits_of(&local),
                2 * depth - 1,
            ),
            (
                "every changed variable declared before the nest",
                loop_body_visits_of(&outside),
                3 * depth - 1,
            ),
        ] {
            assert_eq!(visits, expected, "{shape}, depth {depth}: loop-body walks");
        }
    }
}

/// The measured bound where growth stays super-linear: every level carries a chain
/// `v_3 = v_2; v_2 = v_1; v_1 = s` over variables declared one level up, so a level's first walk
/// needs four passes, and each of its passes enters the level below in a new environment (the
/// chain's variables are in it), which no earlier walk can stand in for. Warm-started, every such
/// walk after a level's first converges in one pass, so the count is d² + d - 1: quadratic in
/// depth, where the cold restarts made it exponential. Each walk's cost grows with its environment
/// as well, so the compile-work budget refuses such chains once they are long and deep (below).
#[test]
fn loop_nest_with_a_chain_at_every_level_is_quadratic() {
    for depth in [1, 2, 3, 6, 12, 24] {
        let source = format!(
            "module sigil;\nfn f(s: i64 @Secret, c: bool) -> i64 @Secret {{\n{}return 0;\n}}\n",
            nested_loops(
                depth,
                |level| {
                    let mut open = "while c {\n".to_owned();
                    if level > 0 {
                        let above = level - 1;
                        open.push_str(&format!(
                            "v{above}_3 = v{above}_2;\nv{above}_2 = v{above}_1;\nv{above}_1 = s;\n"
                        ));
                    }
                    if level + 1 < depth {
                        for link in 1..=3 {
                            open.push_str(&format!("let mut v{level}_{link}: i64 = 0;\n"));
                        }
                    }
                    open
                },
                ""
            )
        );
        assert_eq!(
            loop_body_visits_of(&source),
            depth * depth + depth - 1,
            "chain nest of depth {depth}: loop-body walks"
        );
    }
}

/// The guard-closure nest (round 3, a Rust port of the hub's `gen_guard_closure.py`): `depth` nested
/// `while` loops, each guard building a closure whose body holds the next loop, each body raising
/// the local the next guard's closure captures.
fn guard_closure_nest(depth: usize) -> String {
    fn level(j: usize, depth: usize, out: &mut String) {
        out.push_str(&format!("let mut v{j}: i64 = 0;\n"));
        if j + 1 == depth {
            out.push_str(&format!("while c {{\nv{j} = s;\n}}\n"));
            return;
        }
        out.push_str(&format!(
            "while run(fn(x: i64) -> bool {{\nlet t{j}: i64 @Secret = v{j};\n"
        ));
        level(j + 1, depth, out);
        out.push_str(&format!("return c;\n}}, 0) {{\nv{j} = s;\n}}\n"));
    }
    let mut out = String::from(
        "module tool;\nfn run(f: Fn(i64) -> bool, x: i64) -> bool {\nreturn f(x);\n}\n\
         fn top(s: i64 @Secret, c: bool) -> i64 @Secret {\n",
    );
    level(0, depth, &mut out);
    out.push_str("return 0;\n}\n");
    out
}

/// The chain nest (a Rust port of the hub's `gen_chain.py`, its `local` and `outside` variants):
/// `depth` nested `while c` levels; level k assigns the `links` locals of level k-1 in a chain
/// ending in the @Secret `s`, so each level's fixpoint needs `links + 1` passes. `outside` declares
/// every chain's locals before the nest instead of one level up.
fn chain_nest(depth: usize, links: usize, outside: bool) -> String {
    let mut out = String::from("module tool;\nfn f(s: i64 @Secret, c: bool) -> i64 @Secret {\n");
    if outside {
        for k in 0..depth - 1 {
            for j in 0..links {
                out.push_str(&format!("let mut a{k}_{j}: i64 = 0;\n"));
            }
        }
    }
    for k in 0..depth {
        out.push_str("while c {\n");
        if k > 0 {
            for j in 0..links {
                let source = if j + 1 < links {
                    format!("a{}_{}", k - 1, j + 1)
                } else {
                    "s".to_owned()
                };
                out.push_str(&format!("a{}_{j} = {source};\n", k - 1));
            }
        }
        if k + 1 < depth && !outside {
            for j in 0..links {
                out.push_str(&format!("let mut a{k}_{j}: i64 = 0;\n"));
            }
        }
    }
    for _ in 0..depth {
        out.push_str("}\n");
    }
    out.push_str("return 0;\n}\n");
    out
}

/// The guard-closure nest (round 3): d nested `while` loops, each guard building a closure whose
/// body holds the next loop, each body raising the local the next guard's closure captures. A loop
/// inside such a closure is entered from the guard's evaluation at the loop's entry and from its
/// evaluations at every pass and at the head, in three states that every walk of the `while`
/// around it cycles through (`LOOP_MEMO_WALKS_PER_SITE`). With three walks kept per site every
/// repeat replays, and the count is 5 * 2^(d-1) - 3, the same as keeping every walk; one kept walk
/// gave 3,343 at depth 8 and two 1,680, against 637. The count is still exponential: the regions a
/// guard's closure mints shift the ids every deeper loop sees, so deeper loops keep meeting entries
/// no walk has had. The compile-work budget bounds it (refused from depth 14, below); it is pinned
/// exactly so that a change in either direction shows.
#[test]
fn loop_nest_through_guard_closures_replays_every_repeated_entry() {
    for depth in [1, 2, 3, 6, 10] {
        assert_eq!(
            loop_body_visits_of(&guard_closure_nest(depth)),
            5 * (1 << (depth - 1)) - 3,
            "guard-closure nest of depth {depth}: loop-body walks"
        );
    }
}

/// T2 ND-1 — THE TAINT VERDICT DOES NOT DEPEND ON THE ORDER THE FUNCTIONS ARE DEFINED IN. The
/// call-summary closure decided whether a function stores through an address it cannot attribute
/// against return facts still rising, so a store through a helper's result was attributed only if
/// the helper had been visited first. On this branch's base the visiting order differed from
/// compile to compile, even within one process, and the helper group below was accepted or
/// refused from compile to compile (110111001110 and 101111101101 over twelve runs of two of its
/// orders); visited in program order, the verdict followed the definition order. The closure now
/// resolves the return facts before anything reads them (`call_summaries`), and each group gets
/// one verdict, exact code sets, in every order of its functions, on each of three compiles. Since
/// the T3 review (B4) each group also gets one total of the taint pass's work in every order, so
/// the compilation budget's verdict, which reads that total, cannot follow the order either:
///
/// - helper: `g` returns its parameter, `a` stores a secret through `g(p)`, and `top` passes `a`
///   one buffer and returns another. Accepted: the store is attributed to `a`'s parameter, so
///   `top`'s other buffer stays clean.
/// - chain: the same, with `g` returning `h(p)` and `h` its parameter. Accepted.
/// - edge: `a` hands `g(p)` to `w`, which stores the secret through its parameter. Accepted.
/// - mutual: `a` returns its pointer when `n == 0` and otherwise stores through `g(p, s, n)`,
///   which returns `a(p, s, n - 1)`. Refused with T001 in every order: `g` returns `a`'s result,
///   which may alias `p`, just after the call to `a` wrote the secret through `p`'s slot, so `g`,
///   declared @Public, hands its caller a pointer into a buffer that may hold the secret (the
///   returned-pointer sink). Before, a second T001 fell on `top`'s `return other`, the call to `a`
///   read as a write no region names; it is gone in every order. That store can also land at the
///   0 `a` returns after its own store, from depth 2: the open shape CA-1 (SR-027's row), which
///   the order used to refuse by chance and the strata do not.
/// - selfrec: `a` stores through its own recursive result, `a(p, s, n - 1)`, and returns `p` on
///   every path, so every store lands in `p`'s buffer. Refused in both orders before: the closure
///   read `a`'s return fact in the visit that raised it, before raising it. Accepted in both: the
///   store is attributed to `a`'s arguments, as `a`'s own walk attributes it, and `top`'s other
///   buffer stays clean. Its control stores through `p + n - n` instead, accepted before too. (An
///   `a` that returns a constant after its store, as this pin's first version did, stores at that
///   constant from depth 2: CA-1 again, accepted here and not pinned.)
#[test]
fn the_taint_verdict_does_not_depend_on_definition_order() {
    fn every_order<'a>(items: &[(&'a str, &'a str)]) -> Vec<Vec<(&'a str, &'a str)>> {
        if items.len() <= 1 {
            return vec![items.to_vec()];
        }
        let mut orders = Vec::new();
        for (i, first) in items.iter().enumerate() {
            let mut rest = items.to_vec();
            rest.remove(i);
            for mut order in every_order(&rest) {
                order.insert(0, *first);
                orders.push(order);
            }
        }
        orders
    }
    let top = "fn top(s: i64 @Secret) -> i64 {\n    let buf = alloc(8);\n    let other = alloc(8);\n    \
               let r: i64 @Secret = a(buf, s);\n    return other;\n}";
    let top_n = "fn top(s: i64 @Secret, k: i64) -> i64 {\n    let buf = alloc(8);\n    \
                 let other = alloc(8);\n    let r: i64 @Secret = a(buf, s, k);\n    return other;\n}";
    let returns_p = "fn g(p: i64) -> i64 { return p; }";
    let groups = [
        (
            "helper",
            vec![
                ("g", returns_p),
                (
                    "a",
                    "fn a(p: i64, s: i64 @Secret) -> i64 @Secret { store8(g(p), s); return 0; }",
                ),
                ("top", top),
            ],
            &[][..],
        ),
        (
            "chain",
            vec![
                ("h", "fn h(p: i64) -> i64 { return p; }"),
                ("g", "fn g(p: i64) -> i64 { return h(p); }"),
                (
                    "a",
                    "fn a(p: i64, s: i64 @Secret) -> i64 @Secret { store8(g(p), s); return 0; }",
                ),
                ("top", top),
            ],
            &[][..],
        ),
        (
            "edge",
            vec![
                ("g", returns_p),
                (
                    "w",
                    "fn w(q: i64, s: i64 @Secret) -> i64 @Secret { store8(q, s); return 0; }",
                ),
                (
                    "a",
                    "fn a(p: i64, s: i64 @Secret) -> i64 @Secret { let r: i64 @Secret = w(g(p), s); \
                     return 0; }",
                ),
                ("top", top),
            ],
            &[][..],
        ),
        (
            "mutual",
            vec![
                (
                    "a",
                    "fn a(p: i64, s: i64 @Secret, n: i64) -> i64 { if n == 0 { return p; } \
                     store8(g(p, s, n), s); return 0; }",
                ),
                (
                    "g",
                    "fn g(p: i64, s: i64 @Secret, n: i64) -> i64 { return a(p, s, n - 1); }",
                ),
                ("top", top_n),
            ],
            &["T001"][..],
        ),
        (
            "selfrec",
            vec![
                (
                    "a",
                    "fn a(p: i64, s: i64 @Secret, n: i64) -> i64 @Secret { \
                     if n == 0 { return p; } store8(a(p, s, n - 1), s); return p; }",
                ),
                ("top", top_n),
            ],
            &[][..],
        ),
        (
            "selfrec control",
            vec![
                (
                    "a",
                    "fn a(p: i64, s: i64 @Secret, n: i64) -> i64 @Secret { \
                     if n == 0 { return p; } store8(p + n - n, s); return p; }",
                ),
                ("top", top_n),
            ],
            &[][..],
        ),
    ];
    for (group, functions, expected) in &groups {
        let mut totals: Option<(Vec<&str>, Vec<u64>)> = None;
        for order in every_order(functions) {
            let names: Vec<&str> = order.iter().map(|(name, _)| *name).collect();
            let texts: Vec<&str> = order.iter().map(|(_, text)| *text).collect();
            let source = format!("module tool;\n{}\n", texts.join("\n"));
            for compile in 0..3 {
                let (result, passes) = sigil_compiler::taint_check::taint_steps_per_pass(|| {
                    compile_named_module("nd1_order.sigil", source.clone())
                });
                let mut codes: Vec<String> = match result {
                    Ok(_) => Vec::new(),
                    Err(e) => e
                        .diagnostics()
                        .iter()
                        .map(|d| d.code().as_str().to_owned())
                        .collect(),
                };
                codes.sort();
                assert_eq!(
                    codes, *expected,
                    "{group}, defined as {names:?}, compile {compile}: exact code set"
                );
                match &totals {
                    None => totals = Some((names.clone(), passes)),
                    Some((first, expected_passes)) => assert_eq!(
                        &passes, expected_passes,
                        "{group}, defined as {names:?}, compile {compile}: the taint pass's total \
                         against {first:?}"
                    ),
                }
            }
        }
    }
}
/// T2 ND-1 — the return facts take their LEAST solution, and that is the sound one, not only the
/// precise one (`call_summaries_visiting`). `g` passes a count down its recursion and returns 7,
/// so `a`'s `store8(g(5), s)` writes the secret at a constant address no region names, and
/// `top`'s buffer may be the one it lands in. In the least solution `g` returns no pointer, the
/// store taints UNKNOWN as a store at a bare constant does, and `top` returning its buffer is
/// refused. A larger solution, `g` pointer-returning because its `return g(n - 1)` says so of
/// itself, would attribute the store to a fresh buffer and accept `top`.
#[test]
fn a_store_through_a_recursive_count_is_unattributed() {
    let source = "module tool;\n\
                  fn g(n: i64) -> i64 { if n == 0 { return 7; } return g(n - 1); }\n\
                  fn a(s: i64 @Secret) -> i64 @Secret { store8(g(5), s); return 0; }\n\
                  fn top(s: i64 @Secret) -> i64 {\n    let buf = alloc(8);\n    \
                  let r: i64 @Secret = a(s);\n    return buf;\n}\n";
    let mut codes: Vec<String> = match compile_named_module("nd1_count.sigil", source) {
        Ok(_) => Vec::new(),
        Err(e) => e
            .diagnostics()
            .iter()
            .map(|d| d.code().as_str().to_owned())
            .collect(),
    };
    codes.sort();
    assert_eq!(codes, ["T001"], "exact code set");
}

/// Compile `source` while measuring the taint pass, and check the verdict a budget case expects:
/// exactly the code set `expected`, and the function's steps over all its walks either past
/// `TAINT_WORK_LIMIT` by at most 5% (`refused`: the counted proof that the walk stopped at the limit
/// and so stopped fast) or within it.
fn assert_budget_verdict(shape: &str, source: &str, expected: &[&str], refused: bool) {
    use sigil_compiler::taint_check::{TAINT_WORK_LIMIT, taint_steps_per_walk};
    let (result, walks) =
        taint_steps_per_walk(|| compile_named_module("ir03_budget.sigil", source.to_owned()));
    let mut codes: Vec<String> = match &result {
        Ok(_) => Vec::new(),
        Err(e) => e
            .diagnostics()
            .iter()
            .map(|d| d.code().as_str().to_owned())
            .collect(),
    };
    codes.sort();
    codes.dedup();
    assert_eq!(codes, expected, "{shape}: exact code set");
    let heaviest = walks.iter().map(|(_, steps)| *steps).max().unwrap_or(0);
    if refused {
        assert!(
            heaviest > TAINT_WORK_LIMIT && heaviest <= TAINT_WORK_LIMIT + TAINT_WORK_LIMIT / 20,
            "{shape}: the refused function stops within 5% of the limit, took {heaviest} steps"
        );
    } else {
        assert!(
            heaviest <= TAINT_WORK_LIMIT,
            "{shape}: the fence finishes under the limit, took {heaviest} steps"
        );
    }
}

/// IR-03, closed by the compile-work budget (owner, 2026-11-11): a function whose walks take more
/// than `taint_check::TAINT_WORK_LIMIT` steps stops walking and is refused with S009, beside
/// whatever its walk reported before it stopped. The nests three review rounds found are refused
/// where they outgrow the budget: the guard-closure nest at depth 14 (4,332,596 steps unbounded)
/// keeps the T001 it is refused with at every depth, and the 12-link chain at depth 48
/// (20,988,523 steps, 33,939,261 with its locals declared before the nest) is refused alone, each
/// in about 1 to 2.5 s on the debug build where the unbounded walks took 2.2, 23.8 and 38.0 s. The
/// fences, the same shapes under the budget (the guard-closure nest at depth 12, 1,082,476 steps,
/// and the chain at depth 12), finish their walks and keep their verdicts.
#[test]
fn the_compile_work_budget_refuses_the_reviews_nests_within_its_limit() {
    for (shape, source, expected, refused) in [
        (
            "the guard-closure nest at depth 14",
            guard_closure_nest(14),
            &["S009", "T001"][..],
            true,
        ),
        (
            "the 12-link chain at depth 48",
            chain_nest(48, 12, false),
            &["S009"][..],
            true,
        ),
        (
            "the 12-link chain at depth 48, its locals declared before the nest",
            chain_nest(48, 12, true),
            &["S009"][..],
            true,
        ),
        (
            "the guard-closure nest at depth 12 (the fence)",
            guard_closure_nest(12),
            &["T001"][..],
            false,
        ),
        (
            "the 12-link chain at depth 12 (the fence)",
            chain_nest(12, 12, false),
            &[][..],
            false,
        ),
    ] {
        assert_budget_verdict(shape, &source, expected, refused);
    }
}

/// Round 4's shapes (Rust ports of the hub's `gen_regions.py`, `gen_wide.py` and `gen_names.py`),
/// one function each: a pointer rebound in `rebinds` branches, so it has that many candidate
/// regions, copied into `copies` locals, then `branches` empty branches.
fn region_sets(rebinds: usize, copies: usize, branches: usize) -> String {
    let mut out = String::from("module tool;\nfn top(c: bool) -> i64 {\nlet mut p = alloc(8);\n");
    out.push_str(&"if c { p = alloc(8); }\n".repeat(rebinds));
    for i in 0..copies {
        out.push_str(&format!("let q{i} = p;\n"));
    }
    out.push_str(&"if c { }\n".repeat(branches));
    out.push_str("return 0;\n}\n");
    out
}

/// A record local with `fields` fields, then `branches` empty branches.
fn wide_record(fields: usize, branches: usize) -> String {
    let declared: Vec<String> = (0..fields).map(|i| format!("f{i}: i64")).collect();
    let built: Vec<String> = (0..fields).map(|i| format!("f{i}: 0")).collect();
    format!(
        "module tool;\nrecord R {{ {} }}\nfn top(c: bool) -> i64 {{\nlet r = R {{ {} }};\n{}\
         return 0;\n}}\n",
        declared.join(", "),
        built.join(", "),
        "if c { }\n".repeat(branches)
    )
}

/// `locals` locals whose names are `bytes` bytes long, then `branches` empty branches.
fn long_names(locals: usize, bytes: usize, branches: usize) -> String {
    let mut out = String::from("module tool;\nfn top(c: bool) -> i64 {\n");
    for i in 0..locals {
        let name = format!("n{i}_{}", "x".repeat(bytes));
        out.push_str(&format!("let {name}: i64 = 0;\n"));
    }
    out.push_str(&"if c { }\n".repeat(branches));
    out.push_str("return 0;\n}\n");
    out
}

/// IR-03 review round 4, B1 — a step pays for what it carries. Every branch copies and merges the
/// whole environment, and an entry costs as much as it holds: a record binding its fields, a
/// pointer its candidate regions, a name its bytes. Charged one step an entry, these shapes stayed
/// far under the budget and ran for 16 s (the regions), 5.3 s (the record) and 5.2 s (names of
/// 25,000 bytes) on the debug build, and their larger twins for minutes; charged by size they are
/// refused at the limit, in about 1 to 2.7 s. Their fences, the same shapes a tenth the size, keep
/// their verdicts. The names are 3,125 bytes since the T3 review (S1), which charges a step per 8
/// bytes of a name where round 4 charged one per 64: the same steps as 25,000 bytes then, so a
/// branch's copy of the environment stays within the refusal's 5% slack.
#[test]
fn the_compile_work_budget_charges_what_each_step_carries() {
    for (shape, source, expected, refused) in [
        (
            "a pointer with 500 candidate regions, copied 100 times, then 500 branches",
            region_sets(500, 100, 500),
            &["S009"][..],
            true,
        ),
        (
            "a record of 2,000 fields, then 2,000 branches",
            wide_record(2000, 2000),
            &["S009"][..],
            true,
        ),
        (
            "30 names of 3,125 bytes, then 800 branches",
            long_names(30, 3_125, 800),
            &["S009"][..],
            true,
        ),
        (
            "a pointer with 50 candidate regions, copied 10 times, then 50 branches (the fence)",
            region_sets(50, 10, 50),
            &[][..],
            false,
        ),
        (
            "a record of 200 fields, then 200 branches (the fence)",
            wide_record(200, 200),
            &[][..],
            false,
        ),
        (
            "30 names of 312 bytes, then 80 branches (the fence)",
            long_names(30, 312, 80),
            &[][..],
            false,
        ),
    ] {
        assert_budget_verdict(shape, &source, expected, refused);
    }
}

/// The review's wide record with named fields (a Rust port of its `gen_wide_names.py`, byte for
/// byte): one record local of `fields` fields, each named with `bytes` bytes, then `branches` empty
/// branches.
fn wide_names(fields: usize, branches: usize, bytes: usize) -> String {
    let names: Vec<String> = (0..fields)
        .map(|i| {
            let short = format!("f{i}_");
            if bytes > short.len() {
                format!("{short}{}", "x".repeat(bytes))[..bytes].to_owned()
            } else {
                format!("f{i}")
            }
        })
        .collect();
    let declared: Vec<String> = names.iter().map(|name| format!("{name}: i64")).collect();
    let built: Vec<String> = names.iter().map(|name| format!("{name}: 0")).collect();
    let mut out = vec![
        "module tool;".to_owned(),
        format!("record R {{ {} }}", declared.join(", ")),
        "fn top(c: bool) -> i64 {".to_owned(),
        format!("    let r = R {{ {} }};", built.join(", ")),
    ];
    out.extend(std::iter::repeat_n("    if c { }".to_owned(), branches));
    out.push("    return 0;".to_owned());
    out.push("}".to_owned());
    out.join("\n") + "\n"
}

/// The T3 review (S1) — a name costs a step per `NAME_BYTES_PER_STEP`, 8, of its bytes wherever it
/// is copied, hashed or compared. At 64 a name of 63 bytes cost nothing beyond its entry, and the
/// review's 1,000-field record branched on 1,000 times took 2.36 µs a step with its fields so named
/// against 1.28 with names of 5 bytes, nearly doubling the time a budget of steps stands for; at 8
/// the most a name below the unit adds is 0.19 µs a step (1.47 with 7-byte names), and longer names
/// pay for their bytes (0.30 µs a step at 63). Pinned on 300 branches: with fields named with 63
/// bytes the function is refused (S009) within its limit; named with 5, the fence, it is not.
#[test]
fn field_names_cost_their_bytes() {
    assert_budget_verdict(
        "a record of 1,000 fields named with 63 bytes, then 300 branches",
        &wide_names(1000, 300, 63),
        &["S009"],
        true,
    );
    assert_budget_verdict(
        "a record of 1,000 fields named with 5 bytes, then 300 branches (the fence)",
        &wide_names(1000, 300, 5),
        &[],
        false,
    );
}

/// `chain_nest`'s function with one more parameter, unused and taint-polymorphic, so the function
/// is walked once per `@Flow` instantiation, three walks of the same body.
fn flow_chain_nest(depth: usize, links: usize) -> String {
    chain_nest(depth, links, false).replacen(
        "fn f(s: i64 @Secret, c: bool)",
        "fn f(x: i64 @Flow, s: i64 @Secret, c: bool)",
        1,
    )
}

/// An actor whose handler `Heavy` runs `chain_nest`'s body, beside a handler `Get` that hands a
/// state read to a @Public sink: S10 walks each handler once per dispatch round before the
/// diagnostic walk.
fn actor_chain_nest(depth: usize, links: usize) -> String {
    let nest = chain_nest(depth, links, false);
    let body = nest
        .split_once("-> i64 @Secret {\n")
        .and_then(|(_, rest)| rest.strip_suffix("return 0;\n}\n"))
        .expect("chain_nest's shape: a header line, the nest, `return 0;`");
    format!(
        "module tool;\nfn pub_sink(x: i64 @Public) -> i64 @Public {{\nreturn x;\n}}\n\
         entry actor Main {{\nstate {{ mut buf: [i64; 2] }}\ninit() {{ buf = [0, 0]; }}\n\
         on Heavy(s: i64 @Secret, c: bool) -> i64 {{\n{body}return 0;\n}}\n\
         on Get() -> i64 {{\nreturn pub_sink(buf[0]);\n}}\n}}\n"
    )
}

/// IR-03 review round 4, S1 — every walk of one function draws on one budget, as the owner's
/// decision has it ("a per-function cap"). A `@Flow` function is walked once per instantiation,
/// three times, and an actor handler once per S10 dispatch round (one here: no handler raises the
/// floors) and once more for its diagnostics. Until S1 each walk started from zero, so these
/// chains were accepted: each walk finishes under the limit (the fences, the same bodies walked
/// once as a plain function), but not the walks of one function together.
#[test]
fn the_compile_work_budget_counts_every_walk_of_a_function() {
    for (shape, source, expected, refused) in [
        (
            "a 12-link chain at depth 16, its three `@Flow` instantiations",
            flow_chain_nest(16, 12),
            &["S009"][..],
            true,
        ),
        (
            "a 12-link chain at depth 18 as an actor handler, its S10 round and diagnostic walk",
            actor_chain_nest(18, 12),
            &["S009"][..],
            true,
        ),
        (
            "the 12-link chain at depth 16, walked once (the fence)",
            chain_nest(16, 12, false),
            &[][..],
            false,
        ),
        (
            "the 12-link chain at depth 18, walked once (the fence)",
            chain_nest(18, 12, false),
            &[][..],
            false,
        ),
    ] {
        assert_budget_verdict(shape, &source, expected, refused);
    }
}

/// IR-03 review round 4, N1 — an S10 walk the budget stopped takes the top floors (fail closed),
/// not the floors the stopped walk had reached. It cannot decide whether the program compiles,
/// since the handler's spent budget refuses it at its diagnostic walk (S009); it decides what is
/// reported beside: the actor's other handlers are checked from those floors, so `Get`, which hands
/// a state read to a @Public sink, is refused too (T001), where the floors a stopped walk reached
/// would have let it through. The fence, the same actor with a light `Heavy`, is accepted.
#[test]
fn an_actor_dispatch_walk_past_the_budget_takes_the_top_floors() {
    assert_budget_verdict(
        "an actor whose handler walks a 12-link chain at depth 48",
        &actor_chain_nest(48, 12),
        &["S009", "T001"],
        true,
    );
    assert_budget_verdict(
        "the same actor with a 2-link chain at depth 4 (the fence)",
        &actor_chain_nest(4, 2),
        &[],
        false,
    );
}

/// The hub's whole-file shapes (IR-03 review round 5), Rust ports of `gen_many.py` that produce its
/// files byte for byte: `count` functions `g0`.., each the guard-closure nest of `depth` (`chain`
/// false) or the 12-link chain of `depth` with its locals one level up (`chain` true), beside `run`.
fn many(chain: bool, count: usize, depth: usize) -> String {
    fn guard(j: usize, depth: usize, out: &mut Vec<String>) {
        out.push(format!("let mut v{j}: i64 = 0;"));
        if j + 1 == depth {
            out.push(format!("while c {{ v{j} = s; }}"));
            return;
        }
        out.push(format!(
            "while run(fn(x: i64) -> bool {{ let t{j}: i64 @Secret = v{j};"
        ));
        guard(j + 1, depth, out);
        out.push(format!("return c; }}, 0) {{ v{j} = s; }}"));
    }
    let links = 12;
    let mut out = vec![
        "module tool;".to_owned(),
        "fn run(f: Fn(i64) -> bool, x: i64) -> bool { return f(x); }".to_owned(),
    ];
    for i in 0..count {
        let mut body = vec![format!(
            "fn g{i}(s: i64 @Secret, c: bool) -> i64 @Secret {{"
        )];
        if chain {
            for k in 0..depth {
                body.push("while c {".to_owned());
                if k > 0 {
                    for j in 0..links {
                        let source = if j + 1 < links {
                            format!("a{}_{}", k - 1, j + 1)
                        } else {
                            "s".to_owned()
                        };
                        body.push(format!("a{}_{j} = {source};", k - 1));
                    }
                }
                if k + 1 < depth {
                    for j in 0..links {
                        body.push(format!("let mut a{k}_{j}: i64 = 0;"));
                    }
                }
            }
            body.push("}".repeat(depth));
        } else {
            guard(0, depth, &mut body);
        }
        body.push("return 0; }".to_owned());
        out.push(body.join("\n"));
    }
    out.join("\n") + "\n"
}

/// The hub's call chain (a Rust port of `gen_callchain.py`, byte for byte): `count` functions,
/// each calling the next, the last writing memory, so the call-summary pass must carry that fact
/// up the whole chain.
fn call_chain(count: usize) -> String {
    let mut out = vec!["module tool;".to_owned()];
    for i in 0..count - 1 {
        out.push(format!(
            "fn f{i}(x: i64) -> i64 {{ return f{}(x); }}",
            i + 1
        ));
    }
    out.push(format!(
        "fn f{}(x: i64) -> i64 {{ let p = alloc(8); store8(p, x); return 0; }}",
        count - 1
    ));
    out.join("\n") + "\n"
}

/// Compile `source` while counting the taint pass's work, and check a compilation-budget case:
/// exactly the code set `expected`, and the first pass's total either past
/// `TAINT_COMPILATION_WORK_LIMIT` by at most `PASS_OVERSHOOT` (`refused`: the counted proof that
/// the pass stopped at the limit, and so stopped fast; the T3 review, N3: it allowed 5%, 2.25 M
/// steps, more than a whole function's budget, so it could not see a walk that ignored the limit)
/// or, for every pass, within it.
fn assert_compilation_verdict(shape: &str, source: &str, expected: &[&str], refused: bool) {
    use sigil_compiler::taint_check::{TAINT_COMPILATION_WORK_LIMIT, taint_steps_per_pass};
    let limit = TAINT_COMPILATION_WORK_LIMIT;
    let (result, passes) =
        taint_steps_per_pass(|| compile_named_module("ir03_whole_file.sigil", source.to_owned()));
    let mut codes: Vec<String> = match &result {
        Ok(_) => Vec::new(),
        Err(e) => e
            .diagnostics()
            .iter()
            .map(|d| d.code().as_str().to_owned())
            .collect(),
    };
    // The refusal is reported once for the compilation, not once per function it stopped.
    let refusals = codes.iter().filter(|code| code.as_str() == "S010").count();
    assert_eq!(
        refusals,
        usize::from(refused),
        "{shape}: S010 reported once when refused"
    );
    codes.sort();
    codes.dedup();
    assert_eq!(codes, expected, "{shape}: exact code set");
    let first = passes.first().copied().unwrap_or(0);
    if refused {
        assert!(
            first > limit && first <= limit + PASS_OVERSHOOT,
            "{shape}: the refused pass stops within {PASS_OVERSHOOT} steps of the limit, took \
             {first} steps"
        );
    } else {
        assert!(
            !passes.is_empty() && passes.iter().all(|&total| total <= limit),
            "{shape}: every pass finishes under the limit, took {passes:?}"
        );
    }
}

/// IR-03 review round 5 — the compilation budget (the owner's cap on the whole compilation): one
/// total per pass counts every function's walks and the work outside them, and past
/// `TAINT_COMPILATION_WORK_LIMIT` the pass analyses no further function and refuses the
/// compilation with S010. The hub's 200 guard-closure nests of depth 12, each refused with T001 and
/// each under its own budget (one takes 0.56 s on the debug build), took 149 s at 80011987; the
/// budget stops them with the T001s of the nests it analysed beside its refusal.
#[test]
fn the_compilation_budget_refuses_200_guard_closure_nests() {
    assert_compilation_verdict(
        "200 guard-closure nests of depth 12",
        &many(false, 200, 12),
        &["S010", "T001"],
        true,
    );
}

/// The hub's 130 chains of depth 16 with 12 links, each accepted under its own budget (1.1 s on
/// the debug build), took 122 s at 80011987 and then failed the formal projection's node ceiling
/// (I013); the compilation budget refuses them first, alone.
#[test]
fn the_compilation_budget_refuses_130_accepted_chains() {
    assert_compilation_verdict(
        "130 accepted chains of depth 16",
        &many(true, 130, 16),
        &["S010"],
        true,
    );
}

/// The ND-1 review's timing chain with a write fact (`gen_timing.py`'s `chainfx`, accepted), one
/// definition per entry, callee first: `f0` stores through its parameter and returns it, each `f{i}`
/// returns `f{i-1}(p)`, `a` calls the chain's last function and stores a secret through its own
/// parameter, and `top` hands `a` one buffer and returns another.
fn write_chain(count: usize) -> Vec<String> {
    let mut defs = vec!["fn f0(p: i64) -> i64 { store8(p, 1); return p; }".to_owned()];
    for i in 1..count {
        defs.push(format!(
            "fn f{i}(p: i64) -> i64 {{ return f{}(p); }}",
            i - 1
        ));
    }
    defs.push(format!(
        "fn a(p: i64, s: i64 @Secret) -> i64 @Secret {{ let q: i64 = f{}(p); store8(p, s); \
         return 0; }}",
        count - 1
    ));
    defs.push(
        "fn top(s: i64 @Secret) -> i64 {\n    let buf = alloc(8);\n    let other = alloc(8);\n    \
         let r: i64 @Secret = a(buf, s);\n    return other;\n}"
            .to_owned(),
    );
    defs
}

/// `items` in a fixed pseudo-random order: a Fisher-Yates shuffle driven by `seed`, the same on
/// every run.
fn shuffled<T>(mut items: Vec<T>, seed: u64) -> Vec<T> {
    let mut state = seed;
    for i in (1..items.len()).rev() {
        state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        let j = usize::try_from(state >> 33).expect("a 31-bit draw fits a usize") % (i + 1);
        items.swap(i, j);
    }
    items
}

/// Type-check `source` and run the taint pass alone, returning its code list and each pass's
/// total (`taint_steps_per_pass`).
fn taint_pass_of(source: &str) -> (Vec<String>, Vec<u64>) {
    use sigil_compiler::taint_check::{check_taints, taint_steps_per_pass};
    let typed = sigil_test_utils::pipeline::typecheck_or_panic(source);
    let (result, passes) = taint_steps_per_pass(|| check_taints(&typed));
    let codes = match result {
        Ok(()) => Vec::new(),
        Err(diagnostics) => diagnostics
            .iter()
            .map(|d| d.code().as_str().to_owned())
            .collect(),
    };
    (codes, passes)
}

/// The T3 review (B4) — the call-summary closure is a worklist that starts in the functions' order
/// by name, so its work is linear in the call graph and does not depend on the order the
/// functions are defined in, and neither does the compilation budget's verdict, which reads the
/// pass's total. The hub's 9,500 functions calling in a chain were refused (S010) while the closure
/// ran in rounds, a round per link of a chain defined caller first; they are accepted far under
/// the budget. The review's 4,047 functions, a chain of 4,045 carrying a write fact beside a caller
/// storing a secret and its `top` (refused caller first at 45,001,655 steps, accepted callee first
/// at 57,737 and in three shuffled orders at 22.6 to 22.8 M), are accepted with one total defined
/// callee first, caller first and in two shuffled orders.
#[test]
fn the_call_summary_closure_costs_one_total_in_every_definition_order() {
    use sigil_compiler::taint_check::TAINT_COMPILATION_WORK_LIMIT;
    let (codes, passes) = taint_pass_of(&call_chain(9500));
    assert!(
        codes.is_empty(),
        "9,500 functions calling in a chain are accepted: {codes:?}"
    );
    assert!(
        passes.len() == 1 && passes[0] < 9500 * 40,
        "the chain's pass costs a bounded number of steps per function: {passes:?}"
    );
    let callee_first = write_chain(4045);
    let orders = [
        ("callee first", callee_first.clone()),
        (
            "caller first",
            callee_first.iter().rev().cloned().collect::<Vec<_>>(),
        ),
        ("shuffled with seed 1", shuffled(callee_first.clone(), 1)),
        ("shuffled with seed 2", shuffled(callee_first.clone(), 2)),
    ];
    let mut first: Option<(&str, Vec<u64>)> = None;
    for (order, defs) in &orders {
        let (codes, passes) = taint_pass_of(&format!("module tool;\n{}\n", defs.join("\n")));
        assert!(
            codes.is_empty(),
            "the write chain defined {order} is accepted: {codes:?}"
        );
        assert!(
            passes.len() == 1 && passes[0] < TAINT_COMPILATION_WORK_LIMIT / 100,
            "the write chain defined {order} costs a bounded number of steps per function: \
             {passes:?}"
        );
        match &first {
            None => first = Some((order, passes)),
            Some((then, expected)) => assert_eq!(
                &passes, expected,
                "the write chain's pass total defined {order}, against {then}"
            ),
        }
    }
}

/// `count` functions calling in a chain, named `f0000`.. so that each caller's name sorts before its
/// callee's (`callers_sort_first`) or after it. Each returns the next one's result and the last its
/// parameter (`writes` false), or each binds the next one's result and returns 0 and the last
/// stores through its parameter (`writes` true).
fn named_chain(count: usize, callers_sort_first: bool, writes: bool) -> String {
    let name = |i: usize| {
        if callers_sort_first {
            format!("f{i:04}")
        } else {
            format!("f{:04}", count - 1 - i)
        }
    };
    let mut out = vec!["module tool;".to_owned()];
    for i in 0..count - 1 {
        out.push(if writes {
            format!(
                "fn {}(x: i64) -> i64 {{ let r: i64 = {}(x); return 0; }}",
                name(i),
                name(i + 1)
            )
        } else {
            format!(
                "fn {}(x: i64) -> i64 {{ return {}(x); }}",
                name(i),
                name(i + 1)
            )
        });
    }
    out.push(if writes {
        format!(
            "fn {}(x: i64) -> i64 {{ store8(x, 1); return 0; }}",
            name(count - 1)
        )
    } else {
        format!("fn {}(x: i64) -> i64 {{ return x; }}", name(count - 1))
    });
    out.join("\n") + "\n"
}

/// T2 ND-1 under the compilation budget, the T3 review (B4) — every visit of the call-summary
/// closure is charged, in stratum 0 (`return_round_weight`) and in stratum 1
/// (`summary_round_weight`). Two chains of 1,000 functions, the same program but for their names:
/// named so that each caller sorts before its callee, every caller is visited before the fact its
/// callee raises rises and again after it (999 more visits); named the other way, never again.
/// Everything else is the same work. A chain returning the last function's parameter raises
/// `returns_pointer` in stratum 0, where a visit pays five units (a name and the result's
/// provenance, one call, resolved twice), so it costs 4,995 units, 1,248 steps, more; a chain
/// whose last function stores through its parameter raises `writes_memory` and `writes_through` in
/// stratum 1, where a visit pays six (a name, a callee, and an edge with one argument's roots and
/// provenance), so it costs 5,994 units, 1,498 steps, more. Uncharged visits leave each pair level.
/// Each chain costs the same defined in reverse: its names, not its definition order, choose the
/// visits.
#[test]
fn the_call_summary_visits_are_charged_in_both_strata() {
    for (writes, extra) in [(false, 1248), (true, 1498)] {
        let mut totals = Vec::new();
        for callers_sort_first in [true, false] {
            let source = named_chain(1000, callers_sort_first, writes);
            let (codes, passes) = taint_pass_of(&source);
            assert!(codes.is_empty(), "the chain is accepted: {codes:?}");
            let mut reversed: Vec<&str> = source.lines().skip(1).collect();
            reversed.reverse();
            let (_, reversed_passes) =
                taint_pass_of(&format!("module tool;\n{}\n", reversed.join("\n")));
            assert_eq!(
                reversed_passes, passes,
                "the chain (writes: {writes}, callers sort first: {callers_sort_first}) costs the \
                 same defined in reverse"
            );
            totals.push(passes.first().copied().unwrap_or(0));
        }
        assert!(
            totals[0] >= totals[1] + extra,
            "the chain (writes: {writes}) whose callers sort first ({} steps) must cost 999 visits, \
             {extra} steps, more than its twin ({} steps)",
            totals[0],
            totals[1]
        );
    }
}

/// The fences: the hub's small files, 10 guard-closure nests (each refused with T001 by the
/// analysis itself), 10 accepted chains and 2,000 functions calling in a chain, finish every pass
/// under the compilation budget with their verdicts unchanged.
#[test]
fn the_compilation_budget_passes_the_whole_file_fences() {
    for (shape, source, expected) in [
        (
            "10 guard-closure nests of depth 12",
            many(false, 10, 12),
            &["T001"][..],
        ),
        (
            "10 accepted chains of depth 16",
            many(true, 10, 16),
            &[][..],
        ),
        (
            "2,000 functions calling in a chain",
            call_chain(2000),
            &[][..],
        ),
    ] {
        assert_compilation_verdict(shape, &source, expected, false);
    }
}

/// IR-03 review round 5 (the owner's point 4) — the formal projection's re-run of the diagnostic
/// pass (`flow_call_instantiations`) is a pass of its own and charges exactly what the diagnostic
/// pass did, so a program that pass accepted under the compilation budget cannot exhaust the
/// budget there. Pinned on a program with `@Flow` functions called from a loop (one, named with 160
/// bytes, calling another), a closure and a call chain: the two totals are equal. Each pass arms its own call summaries, and the summary rounds'
/// order no longer depends on a randomized map, so this equality is also the pin that the charge is
/// deterministic.
#[test]
fn the_formal_re_run_charges_what_the_diagnostic_pass_charged() {
    use sigil_compiler::taint_check::{
        check_taints, flow_call_instantiations, taint_steps_per_pass,
    };
    // A `@Flow` function whose name the re-run's recorder copies at the `@Flow` call in its body:
    // 160 bytes, so the copy costs steps (`NAME_BYTES_PER_STEP`) that both passes must charge.
    let long = format!("wrap_{}", "w".repeat(155));
    let source = format!(
        "{}fn apply(g: Fn(i64) -> bool, x: i64) -> bool {{\nreturn g(x);\n}}\n\
         fn k(c: bool) -> bool {{\nreturn apply(fn(x: i64) -> bool {{\nreturn c;\n}}, 0);\n}}\n\
         fn same(x: i64 @Flow) -> i64 @Flow {{\nreturn x;\n}}\n\
         fn {long}(y: i64 @Flow) -> i64 @Flow {{\nreturn same(y);\n}}\n\
         fn h(s: i64 @Secret, c: bool) -> i64 @Secret {{\nlet mut t: i64 = 0;\n\
         while c {{\nt = f(1, s, c);\nt = f(t, s, c);\nt = {long}(t);\n}}\nreturn t;\n}}\n{}",
        flow_chain_nest(6, 4),
        call_chain(40).replacen("module tool;\n", "", 1)
    );
    let typed = sigil_test_utils::pipeline::typecheck_or_panic(&source);
    let (first, diagnostic_pass) = taint_steps_per_pass(|| check_taints(&typed));
    let codes: Vec<String> = first
        .err()
        .unwrap_or_default()
        .iter()
        .map(|d| format!("{}: {}", d.code().as_str(), d.message()))
        .collect();
    assert!(codes.is_empty(), "the program is taint-clean: {codes:?}");
    let (_, re_run) = taint_steps_per_pass(|| flow_call_instantiations(&typed));
    assert!(
        diagnostic_pass.len() == 1 && diagnostic_pass[0] > 10_000,
        "the measurement saw one pass with real work: {diagnostic_pass:?}"
    );
    assert_eq!(
        re_run, diagnostic_pass,
        "the re-run's total is the diagnostic pass's"
    );
}

/// The review's padded sends (round 5, F1; a Rust port of its `gen2.py sendchain`, byte for byte):
/// `pads` one-line functions, then one function whose 12-link chain nest of `depth` holds `sends`
/// sends in its innermost body, beside the actors they address.
fn padded_sends(pads: usize, depth: usize, sends: usize) -> String {
    let links = 12;
    let mut body = Vec::new();
    for k in 0..depth {
        body.push("while c {".to_owned());
        if k > 0 {
            for j in 0..links {
                let source = if j + 1 < links {
                    format!("a{}_{}", k - 1, j + 1)
                } else {
                    "s".to_owned()
                };
                body.push(format!("a{}_{j} = {source};", k - 1));
            }
        }
        if k + 1 < depth {
            for j in 0..links {
                body.push(format!("let mut a{k}_{j}: i64 = 0;"));
            }
        }
    }
    body.push("w.send(P());\n".repeat(sends));
    body.push("}".repeat(depth));
    let pads: String = (0..pads)
        .map(|i| format!("fn pad{i}(x: i64) -> i64 {{ return x; }}\n"))
        .collect();
    format!(
        "module sigil;\n{pads}\nfn g0(w: ActorRef<Worker>, s: i64 @Secret, c: bool) -> i64 @Secret {{\n{}\n\
         return 0; }}\nentry actor Main {{\n on Start(w: ActorRef<Worker>, c: bool) -> i64 {{\nreturn 0;\n \
         }}\n}}\nactor Worker {{\n on P() {{ }}\n}}\n",
        body.join("\n")
    )
}

/// The review's helpers and callers (round 5, F2; a Rust port of its `gen3.py`, byte for byte):
/// `count` one-line helpers, then `count` callers, each binding `lets` locals through its helper.
fn helpers_and_callers(count: usize, lets: usize) -> String {
    let mut out = vec!["module tool;".to_owned()];
    for i in 0..count {
        out.push(format!("fn g{i}(x: i64) -> i64 {{ return x; }}"));
    }
    for i in 0..count {
        let mut body = format!("let v0 = g{i}(x); ");
        for j in 1..lets {
            body.push_str(&format!("let v{j} = g{i}(v{}); ", j - 1));
        }
        out.push(format!(
            "fn f{i}(x: i64) -> i64 {{ {body}return v{}; }}",
            lets - 1
        ));
    }
    out.join("\n") + "\n"
}

/// T2 review round 5, F1 — a visit costs its steps, not the program's: a send looks up its handler,
/// a spawn its actor's `init` and a closure its lifted body in the pass's index, where each searched
/// every function, and a search outside the index pays a step per function it compares. 12,000
/// sends in one 12-link chain nest of depth 12, in a file padded with 9,900 one-line functions,
/// took 114.6 s of taint analysis at 3d1c6213 (0.97 s unpadded) and is accepted here with its whole
/// pass far under the compilation budget.
#[test]
fn a_send_in_a_padded_file_costs_its_steps_not_the_programs() {
    use sigil_compiler::taint_check::{TAINT_COMPILATION_WORK_LIMIT, taint_steps_per_pass};
    let source = padded_sends(9900, 12, 12_000);
    let (result, passes) =
        taint_steps_per_pass(|| compile_named_module("ir03_sends.sigil", source.clone()));
    let codes: Vec<String> = match &result {
        Ok(_) => Vec::new(),
        Err(e) => e
            .diagnostics()
            .iter()
            .map(|d| d.code().as_str().to_owned())
            .collect(),
    };
    assert!(codes.is_empty(), "the padded sends are accepted: {codes:?}");
    let first = passes.first().copied().unwrap_or(0);
    assert!(
        first > 1_000_000 && first < TAINT_COMPILATION_WORK_LIMIT / 10,
        "the pass counts the sends' work and not the padding's per send: {passes:?}"
    );
}

/// T2 review round 5, F2 — the pass's whole-program facts come from each function's own scan, so a
/// program costs its size, not its square, in time and in memory. One scan of the whole program
/// shared its locals' maps across every function: 4,990 helpers and 4,990 callers of four `let`s
/// each, plain code, took 200 s and 4.8 GB on T1's taint pass (and were refused, S010, at 3d1c6213
/// only after 131,053,617 steps, 228 s and 4.5 GB on the debug CLI); here they take 5.6 s and 548 MB.
/// Pinned on the hub's three sizes: each is accepted, far under the compilation budget, and the
/// pass's total grows with the number of pairs within a step a pair, beside the call summaries' sort
/// of the function names (the T3 review, B4), which grows with their logarithm. Every name a scan
/// copies is charged, so a total linear in the program bounds the copies, and the memory they
/// hold, linearly too.
#[test]
fn helpers_and_callers_cost_their_size_not_its_square() {
    use sigil_compiler::taint_check::{TAINT_COMPILATION_WORK_LIMIT, taint_steps_per_pass};
    let mut per_pair = Vec::new();
    for pairs in [1000, 2000, 4990] {
        let source = helpers_and_callers(pairs, 4);
        let (result, passes) =
            taint_steps_per_pass(|| compile_named_module("ir03_helpers.sigil", source.clone()));
        assert!(
            result.is_ok(),
            "{pairs} helpers and their callers are accepted: {:?}",
            result.err().map(|e| e
                .diagnostics()
                .iter()
                .map(|d| d.code().as_str().to_owned())
                .collect::<Vec<_>>())
        );
        let first = passes.first().copied().unwrap_or(0);
        assert!(
            first > 10_000 && first < TAINT_COMPILATION_WORK_LIMIT / 10,
            "{pairs} pairs: the pass stays far under the compilation budget: {passes:?}"
        );
        per_pair.push((pairs, first as f64 / pairs as f64));
    }
    // The T3 review (B4): the call summaries' canonical order sorts the function names, each
    // compared about log2(functions) times, a unit per comparison and per `NAME_BYTES_PER_STEP`
    // bytes of the name, four units to a step: the one term that grows faster than the program.
    let sort = |pairs: usize| {
        use sigil_compiler::taint_check::NAME_BYTES_PER_STEP;
        let units: usize = (0..pairs)
            .flat_map(|i| [format!("tool::g{i}"), format!("tool::f{i}")])
            .map(|name| 1 + name.len() / NAME_BYTES_PER_STEP)
            .sum();
        f64::from((2 * pairs).ilog2() + 1) * units as f64 / 4.0 / pairs as f64
    };
    let (smallest_pairs, smallest) = per_pair[0];
    let smallest = smallest - sort(smallest_pairs);
    for (pairs, cost) in &per_pair {
        let cost = cost - sort(*pairs);
        assert!(
            (cost - smallest).abs() <= 1.0,
            "the pass is linear in the program beside its sort: {pairs} pairs cost {cost:.2} steps \
             a pair against {smallest:.2} at 1,000 ({per_pair:?})"
        );
    }
}

/// T2 review round 5 (note) — a `@Flow` diagnostic's prefix quotes a bounded excerpt of the
/// function's name: its first 64 bytes and an ellipsis, so the copy every diagnostic keeps does not
/// grow with the name (`name_excerpt`). A qualified name of 64 bytes or fewer is quoted whole: the
/// longest of a `@Flow` function in the corpus is 20.
#[test]
fn a_flow_prefix_quotes_a_bounded_excerpt_of_the_name() {
    // The typed name is qualified by its module (`tool::`): 200 bytes in all, and 64.
    for (bytes, whole) in [(200, false), (64, true)] {
        let name = format!("f{}", "x".repeat(bytes - "tool::".len() - 1));
        let qualified = format!("tool::{name}");
        assert_eq!(
            qualified.len(),
            bytes,
            "the qualified name is {bytes} bytes"
        );
        let source = format!(
            "module tool;\nfn {name}(x: i64 @Flow) -> i64 @Flow {{\nlet s: i64 @Secret = x;\n\
             let z: i64 @Public = s;\nreturn x;\n}}\n"
        );
        let diagnostics = match compile_named_module("ir03_excerpt.sigil", source) {
            Ok(_) => Vec::new(),
            Err(e) => e.diagnostics().to_vec(),
        };
        let prefixed: Vec<&str> = diagnostics
            .iter()
            .map(|d| d.message())
            .filter(|m| m.starts_with("in the @Public instantiation of taint-polymorphic `"))
            .collect();
        assert!(
            !prefixed.is_empty(),
            "{bytes}-byte name: the instantiation's T001 is prefixed"
        );
        let quoted = if whole {
            format!("`{qualified}`: ")
        } else {
            format!("`{}…`: ", &qualified[..64])
        };
        for message in prefixed {
            assert!(
                message.contains(&quoted) && (whole || !message.contains(&qualified)),
                "{bytes}-byte name: the prefix quotes {quoted:?}, got {message:?}"
            );
        }
    }
}

/// A replayed walk reports what the walk would: a @Public sink at the top of the innermost body,
/// which the secret `return` of an earlier iteration makes a leak (W8), is reported exactly as
/// many times at every depth — no skipped walk drops it and no replay repeats it.
#[test]
fn a_replayed_nested_loop_reports_its_diagnostics_once() {
    for depth in [1, 2, 3, 6] {
        let source = format!(
            "module sigil;\nfn pub_sink(x: i64 @Public) -> i64 @Public {{\nreturn x;\n}}\n\
             fn f(s: bool @Secret, c: bool) -> i64 @Secret {{\n{}return 1;\n}}\n",
            nested_loops(
                depth,
                |_| "while c {\n".to_owned(),
                "let k: i64 @Secret = pub_sink(7);\nif s { return 0; } else { }\n"
            )
        );
        let codes: Vec<String> = match sigil_compiler::taint_check::check_taints(
            &sigil_test_utils::pipeline::typecheck_or_panic(&source),
        ) {
            Ok(()) => Vec::new(),
            Err(diagnostics) => diagnostics
                .iter()
                .map(|d| d.code().as_str().to_owned())
                .collect(),
        };
        assert_eq!(codes, ["T001"], "depth {depth}: every diagnostic, in order");
    }
}

#[test]
fn loop_body_visit_counter_counts_passes_not_loops() {
    let changes_state = "module sigil;\n\
         fn f(s: i64 @Secret, c: bool) -> i64 @Secret {\n\
         \x20   let mut x: i64 = 0;\n\
         \x20   while c {\n\
         \x20       x = s;\n\
         \x20   }\n\
         \x20   return x;\n}\n";
    assert_eq!(
        loop_body_visits_of(changes_state),
        2,
        "the pass that raises `x` and the pass that confirms it"
    );
}

/// The steps of each function-body walk the taint pass makes over `source`, by function name, the
/// last record of each (its total over all its walks), and the pass's code list.
fn walks_of(source: &str) -> (Vec<String>, std::collections::BTreeMap<String, u64>) {
    use sigil_compiler::taint_check::{check_taints, taint_steps_per_walk};
    let typed = sigil_test_utils::pipeline::typecheck_or_panic(source);
    let (result, walks) = taint_steps_per_walk(|| check_taints(&typed));
    let codes = match result {
        Ok(()) => Vec::new(),
        Err(diagnostics) => diagnostics
            .iter()
            .map(|d| d.code().as_str().to_owned())
            .collect(),
    };
    (codes, walks.into_iter().collect())
}

/// The steps of the walk of the function named `name` in whatever module it is in.
fn walk_steps(walks: &std::collections::BTreeMap<String, u64>, name: &str) -> u64 {
    let suffix = format!("::{name}");
    walks
        .iter()
        .find_map(|(walked, steps)| walked.ends_with(&suffix).then_some(*steps))
        .unwrap_or_else(|| panic!("a walk of `{name}` was recorded: {walks:?}"))
}

/// The review's guard-closure nest with closures (a Rust port of its
/// `gen_guard_closure_params.py`, byte for byte): the guard-closure nest of `depth` in one function
/// `g0`, whose innermost loop body builds `closures` closures of `params` parameters each.
fn guard_closure_params(depth: usize, closures: usize, params: usize) -> String {
    fn guard(j: usize, depth: usize, inner: &str, out: &mut Vec<String>) {
        out.push(format!("let mut v{j}: i64 = 0;"));
        if j + 1 == depth {
            out.push(format!("while c {{ v{j} = s; {inner} }}"));
            return;
        }
        out.push(format!(
            "while run(fn(x: i64) -> bool {{ let t{j}: i64 @Secret = v{j};"
        ));
        guard(j + 1, depth, inner, out);
        out.push(format!("return c; }}, 0) {{ v{j} = s; }}"));
    }
    let params: Vec<String> = (0..params).map(|i| format!("x{i}: i64")).collect();
    let params = params.join(", ");
    let inner: Vec<String> = (0..closures)
        .map(|i| format!("let g{i} = fn({params}) -> i64 {{ return 0; }};"))
        .collect();
    let mut out = vec![
        "module tool;".to_owned(),
        "fn run(f: Fn(i64) -> bool, x: i64) -> bool { return f(x); }".to_owned(),
        "fn g0(s: i64 @Secret, c: bool) -> i64 @Secret {".to_owned(),
    ];
    guard(0, depth, &inner.join(" "), &mut out);
    out.push("return 0;".to_owned());
    out.push("}".to_owned());
    out.join("\n") + "\n"
}

/// The T3 review (B1) — a node that binds names pays for each at every visit: a closure's
/// parameters and captures where it is built, and a function's parameters and captures at every
/// walk of its body, a step each for the binding and a step for the region each is minted. The
/// review's closure of 4,000 parameters in the innermost loop of the depth-12 guard-closure nest
/// took 1,254,855 steps and 22.9 s on the debug build, uncharged (its one-parameter twin 0.65 s);
/// charged, the function is refused within its limit (S009) beside the nest's T001, while the twin
/// keeps its verdict under the limit. A closure built once, and a function walked once, cost two
/// steps a parameter.
#[test]
fn bound_names_are_charged_at_every_visit() {
    assert_budget_verdict(
        "a 4,000-parameter closure in the depth-12 guard-closure nest",
        &guard_closure_params(12, 1, 4000),
        &["S009", "T001"],
        true,
    );
    assert_budget_verdict(
        "a one-parameter closure in the depth-12 guard-closure nest (the fence)",
        &guard_closure_params(12, 1, 1),
        &["T001"],
        false,
    );
    let params: Vec<String> = (0..4000).map(|i| format!("x{i}: i64")).collect();
    let params = params.join(", ");
    let (codes, walks) = walks_of(&format!(
        "module tool;\nfn wide({params}) -> i64 {{\nreturn 0;\n}}\n\
         fn build(c: bool) -> i64 {{\nlet k = fn({params}) -> i64 {{ return 0; }};\nreturn 0;\n}}\n"
    ));
    assert!(codes.is_empty(), "both functions are accepted: {codes:?}");
    assert!(
        walk_steps(&walks, "wide") >= 8000,
        "a walk of a 4,000-parameter function binds and regions each: {walks:?}"
    );
    assert!(
        walk_steps(&walks, "build") >= 8000,
        "building a 4,000-parameter closure binds and regions each: {walks:?}"
    );
    // An effect clause's binders, the same class (the review, inferred): each visit binds every one.
    let declared: Vec<String> = (0..4000).map(|i| format!("a{i}: i64")).collect();
    let binders: Vec<String> = (0..4000).map(|i| format!("b{i}")).collect();
    let (codes, walks) = walks_of(&format!(
        "module tool;\neffect Wide {{ fn op({}) -> i64; }}\nfn provider() -> i64 {{ return 1; }}\n\
         fn handles() -> i64 {{ return handle provider() {{ Wide.op({}) => 0 }}; }}\n",
        declared.join(", "),
        binders.join(", ")
    ));
    assert!(
        codes.is_empty(),
        "the taint pass accepts the handler: {codes:?}"
    );
    assert!(
        walk_steps(&walks, "handles") >= 8000,
        "a clause of 4,000 binders binds each: {walks:?}"
    );
}

/// The T3 review (B3) — a message quotes an excerpt of a name declared once and quoted at every
/// finding (`name_excerpt`): the callee's parameter in a T001 at a call and a T030 at a `@Flow`
/// call, and the handler's parameter in a T001 at a send. Quoted whole, a parameter named with a
/// megabyte and 1,000 calls took 20.4 s and 3.07 GB through the CLI; each message now holds at most
/// 64 bytes of the name and an ellipsis.
#[test]
fn messages_quote_an_excerpt_of_a_declared_name() {
    let long = "q".repeat(4096);
    let source = format!(
        "module sigil;\nfn f({long}: i64) -> i64 {{ return 0; }}\n\
         fn g({long}: i64 @Flow) -> i64 @Flow {{ return 0; }}\n\
         fn h(s: i64 @Secret, t: i64 @SecretCT, w: ActorRef<Worker>) -> i64 {{\n\
         f(s); f(s); f(s);\ng(t);\nw.send(P(s));\nreturn 0;\n}}\n\
         entry actor Main {{\n on Start(w: ActorRef<Worker>, c: bool) -> i64 {{\nreturn 0;\n }}\n}}\n\
         actor Worker {{\n on P({long}: i64) {{ }}\n}}\n"
    );
    let typed = sigil_test_utils::pipeline::typecheck_or_panic(&source);
    let diagnostics = sigil_compiler::taint_check::check_taints(&typed)
        .err()
        .unwrap_or_default();
    let mut codes: Vec<&str> = diagnostics.iter().map(|d| d.code().as_str()).collect();
    codes.sort_unstable();
    assert_eq!(
        codes,
        ["T001", "T001", "T001", "T001", "T030"],
        "three calls and a send report T001, the @SecretCT `@Flow` argument T030"
    );
    let excerpt = format!("`{}…`", "q".repeat(64));
    for diagnostic in &diagnostics {
        let message = diagnostic.message();
        assert!(
            message.len() < 400 && message.contains(&excerpt),
            "the message quotes a 64-byte excerpt of the parameter's name: {} bytes, {}",
            message.len(),
            message.chars().take(200).collect::<String>()
        );
    }
}

/// The T3 review (B2) — the formal re-run's recorder keeps each `@Flow` function's name once
/// (`FlowCallInstantiations::contexts`), and a site names its context by index: every site under
/// an instantiation kept a copy of the name, and a closure making 4,000 `@Flow` calls in a function
/// named with 100 KB held 1.45 GB.
#[test]
fn the_recorder_keeps_each_instantiations_name_once() {
    use sigil_compiler::taint_check::flow_call_instantiations;
    let name = format!("wrap_{}", "w".repeat(2000));
    let calls = "g(x);\n".repeat(500);
    let source = format!(
        "module tool;\nfn g(x: i64 @Flow) -> i64 @Flow {{ return x; }}\n\
         fn {name}(y: i64 @Flow) -> i64 @Flow {{\nlet k = fn(x: i64) -> i64 {{\n{calls}return 0;\n}};\n\
         return y;\n}}\n"
    );
    let typed = sigil_test_utils::pipeline::typecheck_or_panic(&source);
    let table = flow_call_instantiations(&typed);
    let qualified = format!("tool::{name}");
    assert_eq!(
        table.contexts.keys().cloned().collect::<Vec<_>>(),
        ["tool::g".to_owned(), qualified.clone()],
        "each `@Flow` function's name is kept once"
    );
    let index = table.contexts[&qualified];
    let under_wrap = table
        .sites
        .keys()
        .filter(|(context, _)| context.is_some_and(|(at, _)| at == index))
        .count();
    assert_eq!(
        under_wrap,
        3 * 500,
        "each of the closure's 500 calls is recorded under each of the three instantiations"
    );
}

/// The T3 review (S2) — the scan for a `@Flow` position (`has_flow_position`) costs a step per 64
/// parameters wherever it is made, at every `let` among other places: a function of 6,400
/// parameters binding 100 locals pays 100 steps at each, at least 10,000 more than binding none.
#[test]
fn a_flow_position_scan_is_charged_at_every_let() {
    let params: Vec<String> = (0..6400).map(|i| format!("x{i}: i64")).collect();
    let params = params.join(", ");
    let lets: String = (0..100).map(|i| format!("let v{i}: i64 = 0;\n")).collect();
    let (codes, walks) = walks_of(&format!(
        "module tool;\nfn none({params}) -> i64 {{\nreturn 0;\n}}\n\
         fn some({params}) -> i64 {{\n{lets}return 0;\n}}\n"
    ));
    assert!(codes.is_empty(), "both functions are accepted: {codes:?}");
    let (none, some) = (walk_steps(&walks, "none"), walk_steps(&walks, "some"));
    assert!(
        some >= none + 100 * 100,
        "100 lets in a 6,400-parameter function cost at least 10,000 steps: {some} against {none}"
    );
}

/// The T3 review (S2) — a loop walk's diagnostics are charged by their size each time the walk is
/// recorded or replayed (`charge_diagnostics`). W8's nest of three loops, whose innermost body
/// calls a sink after an earlier iteration's secret `return` (`a_replayed_nested_loop_reports_its_
/// diagnostics_once`), with a sink named with 6,400 bytes, which the T001 quotes: at least a
/// hundred steps more than the same program with the sink's parameter declared @Secret, which
/// reports nothing, the same nodes and names walked.
#[test]
fn a_loop_walks_diagnostics_are_charged_by_their_size() {
    let sink = format!("sink_{}", "x".repeat(6400));
    let program = |label: &str| {
        format!(
            "module sigil;\nfn {sink}(x: i64 {label}) -> i64 {label} {{\nreturn x;\n}}\n\
             fn f(s: bool @Secret, c: bool) -> i64 @Secret {{\n{}return 1;\n}}\n",
            nested_loops(
                3,
                |_| "while c {\n".to_owned(),
                &format!("let k: i64 @Secret = {sink}(7);\nif s {{ return 0; }} else {{ }}\n")
            )
        )
    };
    let (reported, reported_walks) = walks_of(&program("@Public"));
    let (quiet, quiet_walks) = walks_of(&program("@Secret"));
    assert!(
        !reported.is_empty() && reported.iter().all(|code| code == "T001") && quiet.is_empty(),
        "the @Public sink is reported, the @Secret one is not: {reported:?}, {quiet:?}"
    );
    let (reported, quiet) = (
        walk_steps(&reported_walks, "f"),
        walk_steps(&quiet_walks, "f"),
    );
    assert!(
        reported >= quiet + 100,
        "the recorded T001 costs its 6,400-byte name: {reported} against {quiet}"
    );
}

/// The T3 review (S2) — a `let` that shadows an outer name keeps the outer binding and puts it back
/// at the end of its block, each a step per field of a record (`Shadow::weight`): 50 blocks
/// shadowing a record of 1,000 fields cost at least 1,500 steps a block more than 50 blocks binding
/// a fresh name (1,002 to keep it and 1,002 to put it back).
#[test]
fn a_restored_shadow_is_charged_by_what_it_holds() {
    let declared: Vec<String> = (0..1000).map(|i| format!("f{i}: i64")).collect();
    let built: Vec<String> = (0..1000).map(|i| format!("f{i}: 0")).collect();
    let body = |inner: &str| {
        format!(
            "let r = R {{ {} }};\n{}return 0;\n",
            built.join(", "),
            format!("if c {{ let {inner} = 0; }}\n").repeat(50)
        )
    };
    let (codes, walks) = walks_of(&format!(
        "module tool;\nrecord R {{ {} }}\nfn shadows(c: bool) -> i64 {{\n{}}}\n\
         fn fresh(c: bool) -> i64 {{\n{}}}\n",
        declared.join(", "),
        body("r"),
        body("q")
    ));
    assert!(codes.is_empty(), "both functions are accepted: {codes:?}");
    let (shadows, fresh) = (walk_steps(&walks, "shadows"), walk_steps(&walks, "fresh"));
    assert!(
        shadows >= fresh + 50 * 1500,
        "50 shadows of a 1,000-field record kept and put back: {shadows} against {fresh}"
    );
}

/// The T3 review (S2) — `regions_of` pays a step per region it unions into a node
/// (`union_regions`): a pointer with 101 candidate regions offset in 100 `let`s costs at least 100
/// steps a `let` more than the same pointer copied, which reads the same regions without a union.
#[test]
fn a_union_of_candidate_regions_is_charged_by_its_regions() {
    let body = |value: &str| {
        format!(
            "let mut p = alloc(8);\n{}{}return 0;\n",
            "if c { p = alloc(8); }\n".repeat(100),
            (0..100)
                .map(|i| format!("let x{i} = {value};\n"))
                .collect::<String>()
        )
    };
    let (codes, walks) = walks_of(&format!(
        "module tool;\nfn offsets(c: bool) -> i64 {{\n{}}}\nfn copies(c: bool) -> i64 {{\n{}}}\n",
        body("p + 0"),
        body("p")
    ));
    assert!(codes.is_empty(), "both functions are accepted: {codes:?}");
    let (offsets, copies) = (walk_steps(&walks, "offsets"), walk_steps(&walks, "copies"));
    assert!(
        offsets >= copies + 100 * 100,
        "100 offsets of a 101-region pointer: {offsets} against {copies}"
    );
}

/// The T3 review (S2) — each `@Flow` call the walk passes is recorded for the formal re-run
/// (`record_flow_call`), a step a call in both passes: 500 calls to a `@Flow` function in a closure
/// cost exactly 500 steps more than 500 calls to its plain twin, the calls otherwise the same work.
#[test]
fn each_flow_call_recorded_is_charged() {
    let calls = |callee: &str| format!("{callee}(x);\n").repeat(500);
    let (codes, walks) = walks_of(&format!(
        "module tool;\nfn g(x: i64 @Flow) -> i64 @Flow {{ return x; }}\n\
         fn h(x: i64) -> i64 {{ return x; }}\n\
         fn calls_g(y: i64) -> i64 {{\nlet k = fn(x: i64) -> i64 {{\n{}return 0;\n}};\nreturn y;\n}}\n\
         fn calls_h(y: i64) -> i64 {{\nlet k = fn(x: i64) -> i64 {{\n{}return 0;\n}};\nreturn y;\n}}\n",
        calls("g"),
        calls("h")
    ));
    assert!(codes.is_empty(), "the program is accepted: {codes:?}");
    let (flow, plain) = (walk_steps(&walks, "calls_g"), walk_steps(&walks, "calls_h"));
    assert_eq!(
        flow,
        plain + 500,
        "each of the 500 `@Flow` calls is charged one step to record"
    );
}

/// The T3 review (S2) — `perform` reaches the taint pass (effect handlers are refused later, when
/// they are lowered, E004), and finding its operation in its effect pays a step per operation
/// compared (`find_effect_op`): 100 performs of the last of 640 operations cost at least 639 steps
/// each more than 100 performs of the first.
#[test]
fn an_effect_operation_search_is_charged_by_what_it_compares() {
    let ops: String = (0..640)
        .map(|i| format!("fn op{i}(a: i64) -> i64; "))
        .collect();
    let performs = |op: &str| format!("perform Big.{op}(1);\n").repeat(100);
    let (codes, walks) = walks_of(&format!(
        "module tool;\neffect Big {{ {ops}}}\nfn last() -> i64 {{\n{}return 0;\n}}\n\
         fn first() -> i64 {{\n{}return 0;\n}}\n",
        performs("op639"),
        performs("op0")
    ));
    assert!(codes.is_empty(), "the taint pass accepts both: {codes:?}");
    let (last, first) = (walk_steps(&walks, "last"), walk_steps(&walks, "first"));
    assert!(
        last >= first + 100 * 639,
        "100 searches through 640 operations: {last} against {first}"
    );
}

/// Run the taint pass over `source` starting `taken` steps into its compilation budget
/// (`taint_pass_starting_at`), returning its code list, each pass's total and each walk's record.
fn taint_pass_from(source: &str, taken: u64) -> (Vec<String>, Vec<u64>, Vec<(String, u64)>) {
    use sigil_compiler::taint_check::{
        check_taints, taint_pass_starting_at, taint_steps_per_pass, taint_steps_per_walk,
    };
    let typed = sigil_test_utils::pipeline::typecheck_or_panic(source);
    let ((result, passes), walks) = taint_steps_per_walk(|| {
        taint_steps_per_pass(|| taint_pass_starting_at(taken, || check_taints(&typed)))
    });
    let codes = match result {
        Ok(()) => Vec::new(),
        Err(diagnostics) => diagnostics
            .iter()
            .map(|d| d.code().as_str().to_owned())
            .collect(),
    };
    (codes, passes, walks)
}

/// How far past `TAINT_COMPILATION_WORK_LIMIT` a pass may run once its total is spent: the charge
/// that crossed the limit, and the work of the constructs open at it as the walk unwinds, each
/// charged (a block puts back what its `let`s shadowed, a branch merges its arms), which is at most
/// what the walk had already done. Measured: 1 step stopping a scan, 126 stopping before any walk,
/// 376 and 454 in the hub's whole-file shapes, 2,184 in a block of 2,000 `let`s. A pass that ignores
/// the limit in its scans or a walk runs on by the rest of that work (15,000 to 24,000 steps in
/// the programs below, up to a function's whole budget in the hub's shapes).
const PASS_OVERSHOOT: u64 = 4000;

/// The T3 review (S2, N3) — once the pass's total is spent, the scans stop (`scan_stmts`). One
/// function of 20,000 `let`s, the pass armed at the compilation budget: the first statement past
/// the limit gives the scan up, and the pass is refused (S010) within `PASS_OVERSHOOT` of the
/// limit, where finishing the scan costs about 20,000 steps more.
#[test]
fn the_scans_stop_at_the_compilation_budget() {
    use sigil_compiler::taint_check::TAINT_COMPILATION_WORK_LIMIT;
    let lets: String = (0..20_000)
        .map(|i| format!("let v{i}: i64 = {i};\n"))
        .collect();
    let source = format!("module tool;\nfn big() -> i64 {{\n{lets}return 0;\n}}\n");
    let (codes, passes, walks) = taint_pass_from(&source, TAINT_COMPILATION_WORK_LIMIT);
    assert_eq!(codes, ["S010"], "refused once, before any walk");
    assert!(walks.is_empty(), "no function is walked: {walks:?}");
    let total = passes.first().copied().unwrap_or(0);
    assert!(
        total > TAINT_COMPILATION_WORK_LIMIT
            && total <= TAINT_COMPILATION_WORK_LIMIT + PASS_OVERSHOOT,
        "the scan stops at the limit: {passes:?}"
    );
}

/// The T3 review (S2, N3) — once the pass's total is spent, the walk under way stops
/// (`steps_exhausted` reads the pass's total as well as the function's). A function of 4,000
/// `let`s, whose walk is the larger part of its pass, the pass armed so that its total runs out
/// halfway through that walk: refused (S010) within `PASS_OVERSHOOT` of the limit, where finishing
/// the walk costs about half of it more.
#[test]
fn a_walk_stops_at_the_compilation_budget() {
    use sigil_compiler::taint_check::TAINT_COMPILATION_WORK_LIMIT;
    let lets: String = (0..4000)
        .map(|i| format!("let v{i}: i64 = s + {i};\n"))
        .collect();
    let source = format!("module tool;\nfn big(s: i64) -> i64 {{\n{lets}return 0;\n}}\n");
    let (codes, passes, walks) = taint_pass_from(&source, 0);
    assert!(codes.is_empty(), "the function is accepted: {codes:?}");
    let total = passes.first().copied().unwrap_or(0);
    let walk = walks.last().map_or(0, |(_, steps)| *steps);
    assert!(
        walk > 4 * PASS_OVERSHOOT && 2 * walk > total && walk < total,
        "the walk is the larger part of the pass: walk {walk}, pass {total}"
    );
    let taken = TAINT_COMPILATION_WORK_LIMIT - (total - walk / 2);
    let (codes, passes, _) = taint_pass_from(&source, taken);
    assert_eq!(codes, ["S010"], "refused once, the walk stopped");
    let total = passes.first().copied().unwrap_or(0);
    assert!(
        total > TAINT_COMPILATION_WORK_LIMIT
            && total <= TAINT_COMPILATION_WORK_LIMIT + PASS_OVERSHOOT,
        "the walk stops at the limit, not at its end ({} steps on): {passes:?}",
        walk / 2
    );
}

/// The T3 review (S2) — once the pass's total is spent, no further function is analysed
/// (`check_taints`' loop): 50 functions, the pass armed at the compilation budget, are refused
/// (S010) with no walk begun, where walking each would record it.
#[test]
fn no_function_is_walked_after_the_compilation_budget() {
    use sigil_compiler::taint_check::TAINT_COMPILATION_WORK_LIMIT;
    let functions: String = (0..50)
        .map(|i| format!("fn f{i}(x: i64) -> i64 {{ return x; }}\n"))
        .collect();
    let source = format!("module tool;\n{functions}");
    let (codes, passes, walks) = taint_pass_from(&source, TAINT_COMPILATION_WORK_LIMIT);
    assert_eq!(codes, ["S010"], "refused once");
    assert!(walks.is_empty(), "no walk begins: {walks:?}");
    let total = passes.first().copied().unwrap_or(0);
    assert!(
        total > TAINT_COMPILATION_WORK_LIMIT
            && total <= TAINT_COMPILATION_WORK_LIMIT + PASS_OVERSHOOT,
        "the pass stops at the limit: {passes:?}"
    );
    let (codes, _, walks) = taint_pass_from(&source, 0);
    assert!(
        codes.is_empty() && walks.len() == 50,
        "the control, armed at zero, walks all 50: {codes:?}, {} walks",
        walks.len()
    );
}

/// The reviewer's guard-closure nest beside a function that builds closures (the T3 review, round
/// 2, B-1; a Rust port of its `gen_gcn_order.py`, byte for byte, without padding): `hot`, the
/// guard-closure nest of `depth` with `inner` one-parameter closures in its innermost loop, and
/// `cold`, which builds `k` closures once each, in module `module`, defined `hot` first or `cold`
/// first. The type checker numbers a module's closures in the order it lifts them
/// (`{module}::__closure_{N}`), so the two orders give the nest's closures different names.
fn nest_beside_closures(
    module: &str,
    depth: usize,
    inner: usize,
    k: usize,
    hot_first: bool,
) -> String {
    fn guard(j: usize, depth: usize, inner: &str, out: &mut Vec<String>) {
        out.push(format!("let mut v{j}: i64 = 0;"));
        if j + 1 == depth {
            out.push(format!("while c {{ v{j} = s; {inner} }}"));
            return;
        }
        out.push(format!(
            "while run(fn(x: i64) -> bool {{ let t{j}: i64 @Secret = v{j};"
        ));
        guard(j + 1, depth, inner, out);
        out.push(format!("return c; }}, 0) {{ v{j} = s; }}"));
    }
    let inner: Vec<String> = (0..inner)
        .map(|i| format!("let g{i} = fn(x0: i64) -> i64 {{ return 0; }};"))
        .collect();
    let mut lines = Vec::new();
    guard(0, depth, &inner.join(" "), &mut lines);
    let hot = format!(
        "fn hot(s: i64 @Secret, c: bool) -> i64 @Secret {{\n{}\nreturn 0;\n}}",
        lines.join("\n")
    );
    let run = "fn run(f: Fn(i64) -> bool, x: i64) -> bool { return f(x); }".to_owned();
    let builds: Vec<String> = (0..k)
        .map(|i| format!("    let k{i} = fn(y: i64) -> i64 {{ return y; }};"))
        .collect();
    let cold = format!(
        "fn cold(c: bool) -> i64 {{\n{}\n    return 0;\n}}",
        builds.join("\n")
    );
    let defs = if hot_first {
        [run, hot, cold]
    } else {
        [run, cold, hot]
    };
    format!("module {module};\n{}\n", defs.join("\n"))
}

/// The reviewer's chain nest with closures beside a function that builds closures (the T3 review,
/// round 2, B-1; a Rust port of its `gen_chainflip2.py`, byte for byte, for one nest without
/// padding): `hot0`, `depth` nested `while`s each carrying a chain of `links` locals, with `inner`
/// one-parameter closures in its innermost body and `lets` cheap `let`s after the nest (placing the
/// function's total), and `cold`, which builds `k` closures once each, in module `module`, defined
/// `hot0` first or `cold` first.
fn chain_nest_beside_closures(
    module: &str,
    depth: usize,
    links: usize,
    inner: usize,
    lets: usize,
    k: usize,
    hot_first: bool,
) -> String {
    let mut lines = vec!["fn hot0(s: i64 @Secret, c: bool) -> i64 @Secret {".to_owned()];
    for level in 0..depth {
        lines.push("while c {".to_owned());
        if level + 1 == depth {
            for i in 0..inner {
                lines.push(format!("let q{i} = fn(y: i64) -> i64 {{ return y; }};"));
            }
        }
        if level > 0 {
            for j in 0..links {
                let source = if j + 1 < links {
                    format!("a{}_{}", level - 1, j + 1)
                } else {
                    "s".to_owned()
                };
                lines.push(format!("a{}_{j} = {source};", level - 1));
            }
        }
        if level + 1 < depth {
            for j in 0..links {
                lines.push(format!("let mut a{level}_{j}: i64 = 0;"));
            }
        }
    }
    lines.push("}".repeat(depth));
    for i in 0..lets {
        lines.push(format!("let z{i}: i64 = {i};"));
    }
    lines.push("return 0; }".to_owned());
    let hot = lines.join("\n");
    let builds: Vec<String> = (0..k)
        .map(|i| format!("let k{i} = fn(y: i64) -> i64 {{ return y; }};"))
        .collect();
    let cold = format!(
        "fn cold(c: bool) -> i64 {{\n{}\nreturn 0; }}",
        builds.join("\n")
    );
    let defs = if hot_first { [hot, cold] } else { [cold, hot] };
    format!("module {module};\n{}\n", defs.join("\n"))
}

/// The taint pass over `source`, measured (`taint_pass_from`, started at zero): its code set, its
/// pass totals and each function's steps over its walks, by name.
fn closure_order_measure(
    source: &str,
) -> (
    Vec<String>,
    Vec<u64>,
    std::collections::BTreeMap<String, u64>,
) {
    let (mut codes, passes, walks) = taint_pass_from(source, 0);
    codes.sort();
    codes.dedup();
    (codes, passes, walks.into_iter().collect())
}

/// The T3 review, round 2 (B-1) — a closure program costs one total in every definition order. The
/// type checker names a closure `{module}::__closure_{N}`, N the order it lifted the closure in, and
/// the pass sorted and charged its call summaries by those names and charged each construct for the
/// name's bytes: in module `abcdefghij` a closure cost 2 steps a construct while its number had one
/// digit and 3 once it had two, so the reviewer's guard-closure nest (depth 12, one closure
/// innermost) beside ten closures built once cost more defined after them than before them. Keyed
/// by where its literal stands (`keyed_scans`) and charged at a fixed width (`closure_name_steps`),
/// a closure costs the same in both orders: one code set, one pass total and one total for each
/// function's walks. So the budgets give one verdict: started at the compilation budget less that
/// total, both orders end exactly at the limit with the nest's T001 alone, and a step later both
/// are refused, the T001 beside S010 (exact code sets, the review's third round, S1). THE PLANT
/// (`taint_pass_keying_closures_by_name`: closures keyed and charged by name, as before round 3):
/// the same comparisons find the totals differing, and started at the budget less the cheaper
/// total, the cheaper order, the nest first, ends with its T001 alone and the other is refused.
#[test]
fn a_closure_program_costs_one_total_in_every_definition_order() {
    use sigil_compiler::taint_check::{
        TAINT_COMPILATION_WORK_LIMIT, taint_pass_keying_closures_by_name,
    };
    let orders =
        [true, false].map(|hot_first| nest_beside_closures("abcdefghij", 12, 1, 10, hot_first));
    let [hot_first, cold_first] = orders
        .each_ref()
        .map(|source| closure_order_measure(source));
    assert_eq!(
        hot_first, cold_first,
        "the nest defined before the closures and after them: codes, pass totals and walks"
    );
    let total = hot_first.1.first().copied().unwrap_or(0);
    assert!(
        hot_first.1.len() == 1 && total > 0,
        "one pass: {:?}",
        hot_first.1
    );
    let codes_from = |source: &str, taken: u64| {
        let (mut codes, ..) = taint_pass_from(source, taken);
        codes.sort();
        codes.dedup();
        codes
    };
    for (source, order) in orders.iter().zip(["hot first", "cold first"]) {
        assert_eq!(
            codes_from(source, TAINT_COMPILATION_WORK_LIMIT - total),
            ["T001"],
            "{order}: started {total} steps short of the limit, the pass ends at it"
        );
        assert_eq!(
            codes_from(source, TAINT_COMPILATION_WORK_LIMIT - total + 1),
            ["S010", "T001"],
            "{order}: a step later it is refused"
        );
    }
    let planted = orders
        .each_ref()
        .map(|source| taint_pass_keying_closures_by_name(|| closure_order_measure(source)));
    assert!(
        planted[0].1 != planted[1].1 && planted[0].2 != planted[1].2,
        "THE PLANT: keyed and charged by name, the two orders cost different totals: {:?}, {:?}",
        planted[0].1,
        planted[1].1
    );
    let cheaper = planted
        .iter()
        .filter_map(|(_, passes, _)| passes.first().copied())
        .min()
        .unwrap_or(0);
    let [nest_first, nest_after] = orders.each_ref().map(|source| {
        taint_pass_keying_closures_by_name(|| {
            codes_from(source, TAINT_COMPILATION_WORK_LIMIT - cheaper)
        })
    });
    assert_eq!(
        nest_first,
        ["T001"],
        "THE PLANT: started at the budget less the cheaper total, the nest first ends at the limit"
    );
    assert_eq!(
        nest_after,
        ["S010", "T001"],
        "THE PLANT: started at the budget less the cheaper total, the nest after is refused"
    );
}

/// The T3 review, round 2 (B-1) — the hub's closure order group (`cf2_s009flip`, defined nest
/// first, closures first, and shuffled, which is the second order again) gives one verdict: a
/// 17-deep chain nest of 12 links with 13 closures in its innermost body and 5,500 `let`s after it,
/// beside ten closures built once, sized so that, keyed and charged by the closures' names, the
/// nest's walks stayed under `TAINT_WORK_LIMIT` defined first and passed it (S009) defined after
/// them (at 79e0973f). Keyed by where their literals stand and charged at a fixed width, the two
/// orders charge one sequence of steps, so they give one code set and one total for the nest's
/// walks, whether the walks finish or stop at the limit: one sequence stops at one point, and so
/// gives one verdict at any limit. THE PLANT (`taint_pass_keying_closures_by_name`, closures keyed
/// and charged by name) gives two sequences, and the same comparison sees two pairs.
#[test]
fn the_closure_order_flip_gives_one_verdict() {
    use sigil_compiler::taint_check::taint_pass_keying_closures_by_name;
    let orders = [true, false]
        .map(|hot_first| chain_nest_beside_closures("abcdefghij", 17, 12, 13, 5500, 10, hot_first));
    let verdict = |source: &str| {
        let (codes, _, walks) = closure_order_measure(source);
        (codes, walk_steps(&walks, "hot0"))
    };
    let [first, second] = orders.each_ref().map(|source| verdict(source));
    assert_eq!(
        first, second,
        "the nest defined before the closures and after them: codes and the nest's walks"
    );
    let planted = orders
        .each_ref()
        .map(|source| taint_pass_keying_closures_by_name(|| verdict(source)));
    assert_ne!(
        planted[0], planted[1],
        "THE PLANT: keyed and charged by name, the two orders charge two sequences: {planted:?}"
    );
}

/// The taint pass's verdict on `source` compiled whole: its exact code set, sorted.
fn compiled_codes(name: &str, source: &str) -> Vec<String> {
    let mut codes: Vec<String> = match compile_named_module(name, source) {
        Ok(_) => Vec::new(),
        Err(e) => e
            .diagnostics()
            .iter()
            .map(|d| d.code().as_str().to_owned())
            .collect(),
    };
    codes.sort();
    codes.dedup();
    codes
}

/// NC-1 (the T3 review, round 2, S-1) — a function the source names like a lifted closure is not
/// that closure. The type checker names a module's first closure `{module}::__closure_0`, and a
/// function may be spelled `__closure_0` too. The pass filed its call summaries by name, so the two
/// shared one scan and a call to the function read the closure's summary, which stores nothing:
/// `__closure_0(buf, s)` stored the secret in `buf` and the pass accepted `return buf`, which it
/// refuses with the function renamed (`leak`, or `__closure_7`, a name no closure took); only the
/// formal check's internal error stopped the program (the hub's `collide/`: the closure's literal
/// after the function, and in a function defined before it or after it). The pass's index of the
/// functions also gave a closure's construct the function's body to walk in its place (`own body`),
/// and lent the function, called one function away, the closure's capture slots (`slots`). Keyed
/// by function (`keyed_scans`) and looked up apart (`find_function`, `find_closure`), each is
/// refused at its sink with T001, exactly, like its renamed control.
#[test]
fn a_function_named_like_a_closure_is_not_that_closure() {
    let collide = "fn __closure_0(p: i64, s: i64 @Secret) -> i64 @Secret { store8(p, s); return 0; }\n\
                   fn top(s: i64 @Secret) -> i64 {\n    let buf = alloc(8);\n    \
                   let k = fn(y: i64) -> i64 { return y; };\n    \
                   let r: i64 @Secret = __closure_0(buf, s);\n    return buf;\n}\n";
    let before = "fn pre(c: bool) -> i64 { let k0 = fn(y: i64) -> i64 { return y; }; return 0; }\n";
    let own_body = "fn __closure_0(y: i64) -> i64 { return y; }\n\
                    fn top(s: i64 @Secret) -> i64 {\n    let buf = alloc(8);\n    \
                    let k = fn(t: i64 @Secret) -> i64 { store8(buf, t); return 0; };\n    \
                    return buf;\n}\n";
    let slots = "fn __closure_0(p: i64, s: i64 @Secret) -> i64 @Secret { store8(p, s); return 0; }\n\
                 fn mid(p: i64, s: i64 @Secret) -> i64 @Secret { \
                 let r: i64 @Secret = __closure_0(p, s); return 0; }\n\
                 fn top(s: i64 @Secret) -> i64 {\n    let buf = alloc(8);\n    let a = 1;\n    \
                 let b = 2;\n    let k = fn(y: i64) -> i64 { return y + a + b; };\n    \
                 let r: i64 @Secret = mid(buf, s);\n    return buf;\n}\n";
    let cases = [
        ("coll_a", collide.to_owned()),
        ("coll_b", format!("{before}{collide}")),
        ("coll_c", format!("{collide}{before}")),
        ("ctl_a", collide.replace("__closure_0", "leak")),
        ("ctl_b", collide.replace("__closure_0", "__closure_7")),
        ("own body", own_body.to_owned()),
        (
            "own body, renamed",
            own_body.replace("__closure_0", "other"),
        ),
        ("slots", slots.to_owned()),
        ("slots, renamed", slots.replace("__closure_0", "leak")),
    ];
    for (case, body) in cases {
        let source = format!("module tool;\n{body}");
        assert_eq!(
            compiled_codes("nc1.sigil", &source),
            ["T001"],
            "{case}: exact code set\n{source}"
        );
    }
}

/// S9 under the keys (the T3 review, round 2, B-1) — a closure literal is an edge to its lifted
/// body, now under the closure's key (`keyed_scans`), so the function that builds a closure carries
/// the body's writes to its callers whether or not the closure is called: `f` builds a closure that
/// stores a secret it declares at a constant address, and `top`, calling `f`, returns its buffer,
/// which folds the region such a store reaches. Refused at `top`'s return with T001, exactly; its
/// twin, storing a public value, is accepted.
#[test]
fn a_closure_built_in_a_callee_carries_its_writes_to_the_caller() {
    let source = "module tool;
                  fn f(x: i64) -> bool {
    let k = fn(y: i64) -> bool {                   let t: i64 @Secret = 42; store8(2048, t); return true; };
    return true;
}
                  fn top(s: i64 @Secret) -> i64 {
    let buf = alloc(8);
                      let r: bool = f(1);
    return buf;
}
";
    assert_eq!(
        compiled_codes("s9_keys.sigil", source),
        ["T001"],
        "the closure's store reaches the caller of the function that builds it"
    );
    let twin = source.replace("let t: i64 @Secret = 42;", "let t: i64 = 42;");
    assert!(
        compiled_codes("s9_keys.sigil", &twin).is_empty(),
        "the twin storing a public value is accepted"
    );
}

/// NC-2 (the T3 review, round 3, B1 and N1) — two functions the source defines can share a name: a
/// generic's instance and a free function spelled like it (`gk<i64>` and `gk__i64`), a method and a
/// free function spelled like its mangled name (`Box::put` and `Box__put`). One scan stood for
/// both, the last filed, so the function whose closure stores a secret into the buffer `top`
/// returns was read as storing nothing, and the verdict followed the definition order (`gk__i64`
/// defined after `top`: accepted; before it: T001). A name or key filed by more than one scan is
/// now left out of the summaries, and every call naming it takes the program-wide bound: each
/// program is refused with T001, exactly, in both orders, like its control spelled apart (the
/// hub's found/ir03/t3review3/dup). THE COST, counted: the bound refuses such a program where no
/// secret flows too (`dup_generic`, `dup_method`: T001, where each was accepted). Since remediation
/// car C7's backstop the generic rows (`gdup_after`, `gdup_before`, `dup_generic`) no longer reach
/// this rule: a generic's instance may not take the name of a function the source defines, so the
/// type checker refuses each of them first (T285, exactly, in every order). Since car C8's third
/// commit the method rows (`mdup_b`, `mdup_a`, `dup_method`) do not reach it either: name
/// resolution files a method by its mangled name with the module's item names, so a method beside a
/// function spelled like that name is refused first (N002, exactly). No row reaches the shared-name
/// rule now; the controls, spelled apart, reach the taint pass (T001).
#[test]
fn functions_sharing_a_name_share_no_summary() {
    let generic = "fn gk<T>(x: T, p: i64) -> T { let k = fn(y: i64) -> i64 { let t: i64 @Secret = \
                   42; store8(p, t); return y; }; return x; }\n";
    let generic_top = "fn top(s: i64 @Secret) -> i64 {\n    let buf = alloc(8);\n    \
                       let r: i64 = gk(1, buf);\n    return buf;\n}\n";
    let spelled = "fn gk__i64(x: i64, p: i64) -> i64 { let k = fn(y: i64) -> i64 { return y; }; \
                   return x; }\n";
    let record = "record Box { v: i64 }\n";
    let method = "impl Box {\n    fn put(self: Box, p: i64) -> i64 { let k = fn(y: i64) -> i64 { \
                  let t: i64 @Secret = 42; store8(p, t); return y; }; return 0; }\n}\n";
    let method_top = "fn top(s: i64 @Secret) -> i64 {\n    let buf = alloc(8);\n    \
                      let b = Box { v: 1 };\n    let r: i64 = b.put(buf);\n    return buf;\n}\n";
    let mangled = "fn Box__put(b: Box, p: i64) -> i64 { let k = fn(y: i64) -> i64 { return y; }; \
                   return 0; }\n";
    let cases = [
        // Proved the taint pass's T001 on a generic's instance (`gk<i64>`) that shares the name of
        // a function the source defines (`gk__i64`, after `top`). Since car C7's backstop the type
        // checker refuses the program first (T285), so the taint pass is not reached.
        ("gdup_after", format!("{generic}{generic_top}{spelled}")),
        // The same with `gk__i64` before `top`: it proved T001 in this order too; T285 now, the
        // taint pass not reached.
        ("gdup_before", format!("{generic}{spelled}{generic_top}")),
        (
            "gdup_ctl",
            format!(
                "{generic}{generic_top}{}",
                spelled.replace("gk__i64", "other__i64")
            ),
        ),
        // Proved the taint pass's T001 on a method (`Box::put`) beside a free function spelled
        // like its mangled name (`Box__put`, after `top`). Since car C8's third commit name
        // resolution refuses the pair first (N002), so the taint pass is not reached.
        ("mdup_b", format!("{record}{method}{method_top}{mangled}")),
        // The same with `Box__put` before the method: N002 now, the taint pass not reached.
        ("mdup_a", format!("{record}{method_top}{mangled}{method}")),
        (
            "mdup_ctl",
            format!(
                "{record}{method}{method_top}{}",
                mangled.replace("Box__put", "Other__put")
            ),
        ),
        // The counted cost: proved the taint pass's T001 on a generic's instance that shares a
        // declared function's name where no secret flows. Since car C7's backstop the type checker
        // refuses the program first (T285), so the taint pass is not reached.
        (
            "dup_generic, the counted cost",
            "fn gk<T>(x: T, p: i64) -> T { return x; }\n\
             fn gk__i64(x: i64, p: i64) -> i64 { return 7; }\n\
             fn top(s: i64 @Secret) -> i64 {\n    let r: i64 = gk(1, 2);\n    \
             return gk__i64(1, 2);\n}\n"
                .to_owned(),
        ),
        // The counted cost for a method: proved the taint pass's T001 where no secret flows. Since
        // car C8's third commit name resolution refuses the pair first (N002).
        (
            "dup_method, the counted cost",
            format!(
                "{record}impl Box {{\n    fn put(self: Box, p: i64) -> i64 {{ return 0; }}\n}}\n\
                 fn Box__put(b: Box, p: i64) -> i64 {{ return 1; }}\n\
                 fn top(s: i64 @Secret) -> i64 {{\n    let b = Box {{ v: 1 }};\n    \
                 let r: i64 = b.put(8);\n    return Box__put(b, 2);\n}}\n"
            ),
        ),
    ];
    let refused_first = ["gdup_after", "gdup_before", "dup_generic, the counted cost"];
    let refused_at_declaration = ["mdup_b", "mdup_a", "dup_method, the counted cost"];
    for (case, body) in cases {
        let source = format!("module tool;\n{body}");
        let codes: &[&str] = if refused_first.contains(&case) {
            &["T285"]
        } else if refused_at_declaration.contains(&case) {
            &["N002"]
        } else {
            &["T001"]
        };
        assert_eq!(
            compiled_codes("nc2.sigil", &source),
            codes,
            "{case}: exact code set\n{source}"
        );
    }
}

/// KNOWN GAP, CLOSED, both halves (the final review's B3, the hub's NC-3;
/// `tests/attack/KNOWN_GAPS.md`, "A call by a name two functions share is walked against the first
/// one defined"); every row is now a regression, the test keeping its name. The summaries leave a
/// shared name out (NC-2, above), but the walk takes a call's parameter labels and `@Flow` from the
/// first function of that name in program order (`find_function`), so the verdict follows the
/// definition order. With `Box__put` defined first, `top` passing a secret to its public `p` is
/// T001 and its `@Flow` twin is accepted (the twins); with `impl Box` first, the walk reads the
/// method's parameters instead, and only the formal check refuses (I013). A generic's instance
/// beside a free function spelled like it was accepted by the pass in either order and refused only
/// by the formal check's internal I013; since remediation car C7's backstop the type checker
/// refuses it in every order (T285), an ordinary refusal, so that half of the gap is closed and its
/// rows (sh8) are a regression. Since remediation car C8's third commit the method half is closed
/// by refusal too: name resolution files a method by its mangled name with the module's item
/// names, so a method beside a free function spelled like it is refused (N002) in every order,
/// before the walk, where the order had decided between T001, I013 and acceptance (sh5, sh9). sh9
/// with `Box__put` first was accepted, not refused, and one body ran for both of its calls: its
/// refusal is a fix (C8's first review, its N2).
#[test]
fn known_gap_a_call_by_a_shared_name_takes_the_first_definitions_labels() {
    let record = "record Box { v: i64 }\n";
    let secret_method =
        "impl Box {\n    fn put(self: Box, p: i64 @Secret) -> i64 @Secret { return 0; }\n}\n";
    let public_free = "fn Box__put(b: Box, p: i64) -> i64 { return p; }\n";
    let secret_top = "fn top(s: i64 @Secret) -> i64 @Secret {\n    let b = Box { v: 1 };\n    \
                      let r: i64 @Secret = Box__put(b, s);\n    return r;\n}\n";
    let plain_method = "impl Box {\n    fn put(self: Box, p: i64) -> i64 { return 0; }\n}\n";
    let flow_free = "fn Box__put(b: Box, p: i64 @Flow) -> i64 @Flow { return p; }\n";
    let public_top = "fn top(n: i64) -> i64 {\n    let b = Box { v: 1 };\n    \
                      let q: i64 = b.put(n);\n    let r: i64 = Box__put(b, n);\n    \
                      return q + r;\n}\n";
    let generic = "fn gk<T>(x: T, y: i64) -> T { return x; }\n";
    let secret_free = "fn gk__i64(x: i64, y: i64 @Secret) -> i64 { return 1; }\n";
    let generic_top = "fn top(s: i64 @Secret) -> i64 @Secret {\n    \
                       let q: i64 @Secret = gk(1, s);\n    return q;\n}\n";
    let twin = "a regression: the free function defined first, refused at its declaration (N002) \
                where the walk read its own labels";
    let gap = "a regression: the method defined first, refused at its declaration (N002) where the \
               walk read the method's labels and the formal check's internal I013 refused";
    let accepted = "a regression: the free function defined first, refused at its declaration \
                    (N002) where the program was accepted and one body ran for both calls";
    let closed = "a regression: the generic half is closed by refusal, the type checker's T285 in \
                  every order where the formal check's internal I013 refused";
    let cases = [
        (
            "sh5, `Box__put` first",
            format!("{record}{public_free}{secret_method}{secret_top}"),
            &["N002"][..],
            twin,
        ),
        (
            "sh5, `impl Box` first",
            format!("{record}{secret_method}{public_free}{secret_top}"),
            &["N002"][..],
            gap,
        ),
        (
            "sh9, `Box__put` first",
            format!("{record}{flow_free}{plain_method}{public_top}"),
            &["N002"][..],
            accepted,
        ),
        (
            "sh9, `impl Box` first",
            format!("{record}{plain_method}{flow_free}{public_top}"),
            &["N002"][..],
            gap,
        ),
        (
            "sh8, the generic first",
            format!("{generic}{secret_free}{generic_top}"),
            &["T285"][..],
            closed,
        ),
        (
            "sh8, `gk__i64` first",
            format!("{secret_free}{generic}{generic_top}"),
            &["T285"][..],
            closed,
        ),
    ];
    for (case, body, codes, why) in cases {
        let source = format!("module tool;\n{body}");
        assert_eq!(
            compiled_codes("nc3.sigil", &source),
            codes,
            "{case}: exact code set ({why})\n{source}"
        );
    }
}

/// The T3 review, round 3 (B2) — a closure's key never copies its builder's name: keys are
/// `#{rank:08x}#{ordinal:08x}`, eighteen bytes whatever the builder is called. A function building
/// 200 closures costs more than one building a single closure by nearly as many steps when its
/// name is 50,000 bytes as when it is one: the longer name is compared a few more times in a sort
/// of more keys, and copied into none of them. At 0fe509da each of the 200 keys copied the name.
#[test]
fn a_closures_key_does_not_copy_its_builders_name() {
    let program = |name: &str, closures: usize| {
        let builds: String = (0..closures)
            .map(|i| format!("let k{i} = fn(y: i64) -> i64 {{ return y; }}; "))
            .collect();
        format!("module tool;\nfn {name}(c: bool) -> i64 {{ {builds}return 0; }}\n")
    };
    let total = |source: String| {
        let (codes, passes) = taint_pass_of(&source);
        assert!(codes.is_empty(), "the builder is accepted: {codes:?}");
        passes.first().copied().unwrap_or(0)
    };
    let long = "f".repeat(50_000);
    let short_extra = total(program("f", 200)) - total(program("f", 1));
    let long_extra = total(program(&long, 200)) - total(program(&long, 1));
    let name_steps = (long.len() / sigil_compiler::taint_check::NAME_BYTES_PER_STEP) as u64;
    assert!(
        long_extra >= short_extra && long_extra - short_extra <= 2 * name_steps,
        "199 more closures cost {short_extra} steps more under a one-byte name and {long_extra} \
         under a {}-byte name (the name is {name_steps} steps)",
        long.len()
    );
}
