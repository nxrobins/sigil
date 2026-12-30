//! Taint soundness across loop/match EARLY EXITS and lexical SHADOWS (docs/specs/taint-join-soundness.md).
//!
//! FOUND BY ADVERSARIAL VERIFICATION of the #252 control-flow-join fix (5 lenses + a completeness
//! critic, 93 probes). The example/property tests for the join shared the fix's blind spot; these
//! fixtures are the holes those tests missed. Three root causes:
//!
//!  1. **Early exit (`break`/`continue`) was modeled as a no-op**, so the checker kept traversing
//!     the statements AFTER the exit and applied their (taint-lowering) strong updates as if they
//!     ran on the exit path. A secret captured then `break`/`continue`d leaked past the reset. The
//!     fix captures the taint env at each `break`/`continue` and joins it into the loop EXIT / HEAD.
//!  2. **The loop fixpoint bound was a fixed 8**, too small for an N-link copy chain (needs ~N
//!     passes), panicking the compiler on long straight-line loop bodies. The bound is now sized to
//!     the binding count so convergence is guaranteed.
//!  3. **The flat `TaintEnv` conflated a lexically-shadowed inner `let`/pattern binding with an
//!     outer variable of the same name**, so the merge kept the (higher) shadow taint and rejected
//!     safe programs. Shadowed names are now restored to their outer binding at block/arm exit.
//!
//! Every rejection assertion pins the return/decl-sink message so a leak caught for an unrelated
//! reason does not count as a pass; every accept assertion guards against the shadow over-taint.

use sigil_compiler::CompileError;
use sigil_compiler::compile_named_module;

const T001_RETURN: &str = "returning @Secret value from function declared @Public";

fn err_debug(e: &CompileError) -> String {
    format!("{e:?}")
}

/// A program that leaks a secret to a @Public return MUST be rejected at the return sink.
fn assert_leak_rejected(name: &str, source: &str, why: &str) {
    match compile_named_module(name, source) {
        Ok(_) => panic!("SOUNDNESS HOLE: {why}\n--- source ---\n{source}"),
        Err(e) => {
            let d = err_debug(&e);
            assert!(
                d.contains(T001_RETURN),
                "rejected, but NOT at the return sink — not measuring the early-exit leak.\n\
                 wanted: {T001_RETURN:?}\ngot: {d}\n--- source ---\n{source}"
            );
        }
    }
}

/// A safe program (no real leak on any path) MUST compile — guards against the shadow over-taint.
fn assert_compiles(name: &str, source: &str, why: &str) {
    if let Err(e) = compile_named_module(name, source) {
        panic!(
            "FALSE REJECT: {why}\ngot: {}\n--- source ---\n{source}",
            err_debug(&e)
        );
    }
}

// ── Root cause 1: early exit (break / continue) across every loop construct ───────────────────────

#[test]
fn while_continue_skips_reset_is_rejected() {
    assert_leak_rejected(
        "ee_while_continue.sigil",
        r#"module sigil;
fn leak(s: i64 @Secret, c: bool, b: bool) -> i64 {
    let mut x: i64 = 0;
    while c {
        if b {
            x = s;
            continue;
        }
        x = 0;
    }
    return x;
}
"#,
        "continue skips the `x = 0` reset; x is @Secret at loop exit and leaks through the @Public return",
    );
}

#[test]
fn while_break_skips_reset_is_rejected() {
    assert_leak_rejected(
        "ee_while_break.sigil",
        r#"module sigil;
fn leak(s: i64 @Secret, c: bool, b: bool) -> i64 {
    let mut x: i64 = 0;
    while c {
        if b {
            x = s;
            break;
        }
        x = 0;
    }
    return x;
}
"#,
        "break exits with x=@Secret, skipping the trailing x=0; leaks through the @Public return",
    );
}

#[test]
fn for_range_break_dead_reset_is_rejected() {
    assert_leak_rejected(
        "ee_forrange_break.sigil",
        r#"module sigil;
fn leak(s: i64 @Secret, n: i64) -> i64 {
    let mut x: i64 = 0;
    for i in 0..n {
        x = s;
        break;
        x = 0;
    }
    return x;
}
"#,
        "for-range break leaves x=@Secret; the dead x=0 must not lower it",
    );
}

#[test]
fn for_range_continue_skips_reset_is_rejected() {
    assert_leak_rejected(
        "ee_forrange_continue.sigil",
        r#"module sigil;
fn leak(s: i64 @Secret, n: i64, b: bool) -> i64 {
    let mut x: i64 = 0;
    for i in 0..n {
        if b {
            x = s;
            continue;
        }
        x = 0;
    }
    return x;
}
"#,
        "for-range continue skips the reset; x can be @Secret at exit",
    );
}

#[test]
fn for_in_break_skips_reset_is_rejected() {
    assert_leak_rejected(
        "ee_forin_break.sigil",
        r#"module sigil;
fn leak(s: i64 @Secret, b: bool) -> i64 {
    let mut x: i64 = 0;
    for i in [1, 2, 3] {
        if b {
            x = s;
            break;
        }
        x = 0;
    }
    return x;
}
"#,
        "for-in break leaves x=@Secret; the ForIn fixpoint path shares the early-exit gap",
    );
}

#[test]
fn continue_inside_match_arm_in_loop_is_rejected() {
    assert_leak_rejected(
        "ee_match_continue.sigil",
        r#"module sigil;
enum Tag { A, B }
fn leak(s: i64 @Secret, c: bool, t: Tag) -> i64 {
    let mut x: i64 = 0;
    while c {
        match t {
            Tag::A => { x = s; continue; },
            Tag::B => { },
        }
        x = 0;
    }
    return x;
}
"#,
        "continue inside a match arm inside a loop skips the post-match reset",
    );
}

#[test]
fn break_reaches_let_downgrade_sink() {
    // Distinct SINK: the break-skip leak reaches a @Public let-decl downgrade, not just the return.
    match compile_named_module(
        "ee_break_let.sigil",
        r#"module sigil;
fn leak(s: i64 @Secret, c: bool, b: bool) -> i64 {
    let mut x: i64 = 0;
    while c {
        if b {
            x = s;
            break;
        }
        x = 0;
    }
    let y: i64 @Public = x;
    return y;
}
"#,
    ) {
        Ok(_) => panic!("SOUNDNESS HOLE: break-skip leak reached the @Public let-downgrade sink"),
        Err(e) => {
            let d = err_debug(&e);
            assert!(
                d.contains("T001"),
                "must reject the @Secret→@Public let downgrade (T001). got: {d}"
            );
        }
    }
}

#[test]
fn break_bypasses_declassify_barrier() {
    // The break-skip leak launders the RAW secret past the authorized declassify barrier.
    let source = r#"module ext;
cap type Declassify {}
fn leak(s: i64 @Secret, d: Declassify, c: bool, b: bool) -> i64 @Public {
    let mut x: i64 = 0;
    while c {
        if b {
            x = s;
            break;
        }
        x = declassify(s, d);
    }
    return x;
}
"#;
    assert!(
        compile_named_module("ee_declassify.sigil", source).is_err(),
        "SOUNDNESS HOLE: break skipped the declassify barrier, leaking the RAW secret\n{source}"
    );
}

// ── Root cause 2: the fixpoint bound must scale with the copy-chain length (no panic) ──────────────

#[test]
fn long_copy_chain_loop_does_not_panic_and_rejects() {
    // A 12-link copy chain needs ~12 fixpoint passes; a fixed bound of 8 panicked. Must converge and
    // reject (the secret reaches `return a` through the chain).
    let source = r#"module sigil;
fn leak(s: i64 @Secret, c: bool) -> i64 {
    let mut a: i64 = 0;
    let mut b: i64 = 0;
    let mut d: i64 = 0;
    let mut e: i64 = 0;
    let mut f: i64 = 0;
    let mut g: i64 = 0;
    let mut h: i64 = 0;
    let mut j: i64 = 0;
    let mut k: i64 = 0;
    let mut m: i64 = 0;
    let mut n: i64 = 0;
    let mut p: i64 = 0;
    while c {
        a = b; b = d; d = e; e = f; f = g; g = h;
        h = j; j = k; k = m; m = n; n = p; p = s;
    }
    return a;
}
"#;
    // Must NOT panic (the assertion is that this returns Result, not unwinds) and must reject.
    assert_leak_rejected(
        "ee_chain.sigil",
        source,
        "a long copy chain propagates the secret to `return a`; the fixpoint must converge, not panic",
    );
}

// ── Root cause 3: lexical shadows must not conflate with an outer variable (no false reject) ───────

#[test]
fn match_arm_let_shadow_compiles() {
    assert_compiles(
        "ee_shadow_match.sigil",
        r#"module sigil;
enum Choice { A, B }
fn f(s: i64 @Secret, ch: Choice) -> i64 {
    let mut y: i64 = 0;
    match ch {
        Choice::A => { let y: i64 @Secret = s; },
        Choice::B => { y = 0; },
    }
    return y;
}
"#,
        "arm A's `let y` is a block-scoped shadow; the outer y is public on every path",
    );
}

#[test]
fn while_let_shadow_compiles() {
    assert_compiles(
        "ee_shadow_while.sigil",
        r#"module sigil;
fn f(s: i64 @Secret, c: bool) -> i64 {
    let mut y: i64 = 0;
    while c {
        y = 0;
        let y: i64 @Secret = s;
    }
    return y;
}
"#,
        "the loop body's `let y` is a scoped shadow dropped at body end; the outer y stays public",
    );
}

#[test]
fn for_range_let_shadow_compiles() {
    assert_compiles(
        "ee_shadow_for.sigil",
        r#"module sigil;
fn f(s: i64 @Secret, n: i64) -> i64 {
    let mut y: i64 = 0;
    for i in 0..n {
        y = 0;
        let y: i64 @Secret = s;
    }
    return y;
}
"#,
        "same scoped-shadow shape for the ForRange fixpoint body",
    );
}

#[test]
fn match_pattern_name_collision_compiles() {
    assert_compiles(
        "ee_pat_collision.sigil",
        r#"module sigil;
enum Opt { Some(i64), None }
fn f(opt: Opt @Secret) -> i64 {
    let mut x: i64 = 0;
    match opt {
        Opt::Some(x) => { },
        Opt::None => { },
    }
    return x;
}
"#,
        "the pattern-bound `x` (secret payload) is arm-scoped; `return x` is the outer public x",
    );
}

// ── Controls: the fixes must not RE-OPEN the join holes #252 already closed ────────────────────────

#[test]
fn plain_loop_secret_still_rejected() {
    // The original zero-iteration hole must still reject after the early-exit/shadow work.
    assert_leak_rejected(
        "ee_ctrl_while.sigil",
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
        "the zero-iteration path still leaves x @Secret",
    );
}

#[test]
fn safe_early_exit_loop_compiles() {
    // A loop with break/continue but NO secret must still compile.
    assert_compiles(
        "ee_ctrl_safe.sigil",
        r#"module sigil;
fn ok(a: i64, c: bool, b: bool) -> i64 {
    let mut x: i64 = 0;
    while c {
        if b {
            x = a;
            break;
        }
        x = 0;
    }
    return x;
}
"#,
        "break/continue with only public values must compile",
    );
}

// ── Divergence must be EXCLUDED from the merge (found by adversarial re-verification) ─────────────
//
// A branch/arm that diverges (return/break/continue) does not fall through to the code after the
// construct, so its bindings snapshot must NOT be lubbed into the merge — else the ubiquitous
// guard-clause pattern over-taints the falling-through path with the diverging branch's stale value.

/// `if c { return } else { x = <public> }; use(x)` — the then-branch diverges, so only the else path
/// reaches the merge, where x is provably @Public. MUST compile.
#[test]
fn if_divergent_guard_clause_compiles() {
    assert_compiles(
        "ee_div_if.sigil",
        r#"module sigil;
fn f(s: i64 @Secret, c: bool) -> i64 {
    let mut x: i64 = 0;
    x = s;
    if c {
        return 0;
    } else {
        x = 0;
    }
    return x;
}
"#,
        "the diverging then-branch (return) must not be merged; x is @Public on the only live path",
    );
}

/// A match where one arm returns and the other lowers x — only the falling-through arm reaches the
/// merge, so x is @Public. MUST compile.
#[test]
fn match_divergent_arm_compiles() {
    assert_compiles(
        "ee_div_match.sigil",
        r#"module sigil;
enum Choice { A, B }
fn f(s: i64 @Secret, e: Choice) -> i64 {
    let mut x: i64 = 0;
    x = s;
    match e {
        Choice::A => { return 0; },
        Choice::B => { x = 0; },
    }
    return x;
}
"#,
        "the diverging arm A (return) must not be merged; arm B lowers x to @Public",
    );
}

/// A loop body that lowers the outer `y`, then `let`-shadows it @Secret, then breaks — the break's
/// captured env must reflect the OUTER (public) y, not the arm-scoped shadow. MUST compile.
#[test]
fn shadow_captured_by_break_compiles() {
    assert_compiles(
        "ee_shadow_break.sigil",
        r#"module sigil;
fn f(s: i64 @Secret, c: bool) -> i64 {
    let mut y: i64 = 0;
    while c {
        y = 0;
        let y: i64 @Secret = s;
        break;
    }
    return y;
}
"#,
        "the shadow `let y = s` is out of scope at the break's exit target; outer y stays @Public",
    );
}

// ── Collision-shadow across MORE channels (found by a third adversarial round; all false-rejects) ──
//
// A name bound in a body/arm scope (a match PATTERN or a loop VARIABLE) that COLLIDES with an outer
// variable, then flows out via an early exit or the loop var itself, must not over-taint the outer
// variable. These are the pattern/loop-var siblings of the `let`-shadow-in-collectors fix. All are
// over-taints (never leaks — the pre floor keeps the accept direction sound).

#[test]
fn match_pattern_collision_break_compiles() {
    assert_compiles(
        "ee_pat_break.sigil",
        r#"module sigil;
enum Opt { Some(i64), None }
fn f(opt: Opt @Secret, c: bool) -> i64 {
    let mut x: i64 = 0;
    while c {
        match opt {
            Opt::Some(x) => { break; },
            Opt::None => { break; },
        }
    }
    return x;
}
"#,
        "the pattern-bound `x` (secret payload) is arm-scoped; either arm breaks, so the collector must restore the outer x",
    );
}

#[test]
fn match_pattern_collision_continue_compiles() {
    assert_compiles(
        "ee_pat_cont.sigil",
        r#"module sigil;
enum Opt { Some(i64), None }
fn f(opt: Opt @Secret, c: bool) -> i64 {
    let mut x: i64 = 0;
    while c {
        match opt {
            Opt::Some(x) => { break; },
            Opt::None => { continue; },
        }
    }
    return x;
}
"#,
        "same pattern-collision shape reaching the continue collector",
    );
}

/// The range loop var `x` shadows an outer `let mut x` over the body, where it is read into a
/// secret binding; the outer x is never written by the loop and is still @Public (and still
/// assignable) after it. The loop variable itself is immutable, so the body cannot write the
/// secret into it: that shape is exactly T042 (`assigning_the_shadowing_loop_var_is_t042`).
#[test]
fn for_range_loop_var_collision_compiles() {
    assert_compiles(
        "ee_loopvar_range.sigil",
        r#"module sigil;
fn f(s: i64 @Secret, n: i64) -> i64 {
    let mut x: i64 = 0;
    for x in 0..n {
        let y: i64 @Secret = s + x;
    }
    x = x + n;
    return x;
}
"#,
        "the range loop var `x` shadows the outer x over the body; the outer x is never written by the loop",
    );
}

/// The for-in element var `x` is @Secret (the array is) and body-scoped; the outer `let mut x`
/// stays @Public and assignable after the loop.
#[test]
fn for_in_loop_var_collision_compiles() {
    assert_compiles(
        "ee_loopvar_forin.sigil",
        r#"module sigil;
fn f(arr: [i64; 4] @Secret, n: i64) -> i64 {
    let mut x: i64 = 0;
    for x in arr {
        let y: i64 @Secret = x;
    }
    x = x + n;
    return x;
}
"#,
        "the for-in element var `x` is body-scoped; the outer x stays @Public",
    );
}

/// Writing a secret INTO the shadowing loop variable (`for x in .. { x = s; }`) is not a taint
/// question: a loop variable is immutable (range-for spec §2, "Mutation-proof"), so the shape is
/// exactly {T042} in both loop forms. These two programs were the accept fixtures above until
/// SR-035's third review: they compiled only because the body's mutable set was inherited by name
/// and never pruned of the loop variable, which also let `a[x]` keep an elided bounds check.
#[test]
fn assigning_the_shadowing_loop_var_is_t042() {
    for (name, source) in [
        (
            "ee_loopvar_range_assign.sigil",
            r#"module sigil;
fn f(s: i64 @Secret, n: i64) -> i64 {
    let mut x: i64 = 0;
    for x in 0..n {
        x = s;
    }
    return x;
}
"#,
        ),
        (
            "ee_loopvar_forin_assign.sigil",
            r#"module sigil;
fn f(s: i64 @Secret, arr: [i64; 4]) -> i64 {
    let mut x: i64 = 0;
    for x in arr {
        x = s;
    }
    return x;
}
"#,
        ),
    ] {
        let err = compile_named_module(name, source)
            .err()
            .unwrap_or_else(|| panic!("{name}: an assignment to the loop variable compiled"));
        let mut codes: Vec<String> = err
            .diagnostics()
            .iter()
            .map(|d| d.code().as_str().to_string())
            .collect();
        codes.sort();
        codes.dedup();
        assert_eq!(codes, ["T042"], "{name}: exact code set");
    }
}

// ── Implicit flow through secret-guarded control ────────────────────────────────────────────────
//
// These leak a PUBLIC value that is control-DEPENDENT on a secret — no secret VALUE is ever assigned
// (x only ever holds public constants). These were out of scope for #252's DATA-flow join and now
// serve as active regression canaries. `continuation_taint` preserves the controlling label after
// a one-sided early exit,
// and match guards join their label into both the guarded arm and subsequent-arm selection.

/// A secret-guarded `break` controls the loop trip count; the trailing public assignment records it.
/// `x` is only ever assigned public constants, yet `return x` reveals `s > 0` without continuation
/// taint propagation.
#[test]
fn implicit_flow_secret_guarded_break_leak() {
    assert_leak_rejected(
        "ee_impl_break.sigil",
        r#"module sigil;
fn leak(s: i64 @Secret) -> i64 {
    let mut x: i64 = 0;
    for i in 0..10 {
        if s > 0 { break; }
        x = 1;
    }
    return x;
}
"#,
        "secret-guarded break controls whether the public x = 1 runs — continuation pc must stay secret",
    );
}

/// A secret match GUARD selects which arm runs; the arm bodies assign only public constants, yet the
/// merged result reveals the guard. The If path raises pc by its condition; the match-guard path
/// does not unless the guard label is folded into arm selection.
#[test]
fn implicit_flow_secret_match_guard_leak() {
    assert_leak_rejected(
        "ee_impl_guard.sigil",
        r#"module sigil;
enum Choice { A, B }
fn leak(s: i64 @Secret, ch: Choice) -> i64 {
    let mut x: i64 = 0;
    match ch {
        Choice::A if s > 0 => { x = 1; },
        _ => { x = 0; },
    }
    return x;
}
"#,
        "a secret match guard selects the arm and must raise the arm-selection pc",
    );
}

// ── `?` is an early RETURN (FG-1, the 2026-11-10 audit) ─────────────────────────────────────────
//
// `x?` on a `None`/`Err` returns `x` itself from the enclosing function (`wasm.rs` emits `return
// src`), and the code after it runs only when it did not: it is the `match` with a `return` arm
// that it abbreviates. Until FG-1 the taint gate computed the operand's label and nothing else —
// no return sink, no control dependence — so a function declared @Public handed its caller a
// @Secret value, and `sigil forge` printed a tool's @Secret input byte. Every sugared program
// below is pinned beside that explicit spelling, and the two must get the SAME exact code set
// (the twin oracle the audit named); the last test is the over-taint fence.

/// The sorted, deduplicated diagnostic code set of a compile; empty when it compiles.
fn code_set(name: &str, source: &str) -> Vec<String> {
    let mut codes: Vec<String> = match compile_named_module(name, source) {
        Ok(_) => Vec::new(),
        Err(e) => e
            .diagnostics()
            .iter()
            .map(|d| d.code().as_str().to_string())
            .collect(),
    };
    codes.sort();
    codes.dedup();
    codes
}

/// The explicit spelling (the control, checked first) and the sugared program both get exactly
/// `expected`.
fn assert_twins(name: &str, sugared: &str, explicit: &str, expected: &[&str]) {
    assert_eq!(
        code_set(name, explicit),
        expected,
        "{name}: the explicit spelling, exact code set\n--- source ---\n{explicit}"
    );
    assert_eq!(
        code_set(name, sugared),
        expected,
        "{name}: the `?` form, exact code set\n--- source ---\n{sugared}"
    );
}

#[test]
fn try_on_a_secret_option_returns_it_from_a_public_function_like_its_match() {
    assert_twins(
        "fg1_option.sigil",
        r#"module sigil;
pub fn leak(s: Option<i64> @Secret) -> Option<i64> {
    let v: i64 @Secret = s?;
    return Some(1);
}
"#,
        r#"module sigil;
pub fn leak(s: Option<i64> @Secret) -> Option<i64> {
    let mut v: i64 @Secret = 0;
    match s {
        Some(t) => { v = t; },
        None => { return None; },
    }
    return Some(1);
}
"#,
        &["T001"],
    );
}

#[test]
fn try_on_a_secret_result_returns_its_error_payload_like_its_match() {
    assert_twins(
        "fg1_result.sigil",
        r#"module sigil;
pub fn leak(s: Result<i64, i64> @Secret) -> Result<i64, i64> {
    let v: i64 @Secret = s?;
    return Ok(0);
}
"#,
        r#"module sigil;
pub fn leak(s: Result<i64, i64> @Secret) -> Result<i64, i64> {
    let mut v: i64 @Secret = 0;
    match s {
        Ok(t) => { v = t; },
        Err(e) => { return Err(e); },
    }
    return Ok(0);
}
"#,
        &["T001"],
    );
}

/// The audit's end-to-end shape (q10 against q11): a tool helper declared @Public unwraps a
/// @Secret `Err` carrying an input byte, and `tool_main` writes whatever comes back to the host.
#[test]
fn try_in_a_tool_helper_returns_the_secret_input_byte_like_its_explicit_return() {
    let program = |probe_body: &str| {
        format!(
            "module tool;\n\
             fn wrap(s: i64 @Secret) -> Result<i64, i64> @Secret {{\n    return Err(s);\n}}\n\
             fn probe(p: i64) -> Result<i64, i64> {{\n    let s: i64 @Secret = load8(p);\n{probe_body}}}\n\
             pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 ! {{ Alloc }} {{\n\
             \x20   let r: Result<i64, i64> = probe(input_ptr);\n\
             \x20   let out: i64 = alloc(1);\n\
             \x20   match r {{\n\
             \x20       Ok(v) => {{ store8(out, v); }},\n\
             \x20       Err(e) => {{ store8(out, e); }}\n\
             \x20   }}\n\
             \x20   return out * 4294967296 + 1;\n}}\n"
        )
    };
    assert_twins(
        "fg1_tool.sigil",
        &program("    let v: i64 @Secret = wrap(s)?;\n    return Ok(0);\n"),
        &program("    return wrap(s);\n"),
        &["T001"],
    );
}

/// The continuation half: the `?`'s own return is allowed (the function returns @Secret), but
/// the code after it runs only when the operand was `Some`, so a @Public sink there learns that.
#[test]
fn try_leaves_its_operand_on_the_continuation_like_its_match() {
    assert_twins(
        "fg1_continuation.sigil",
        r#"module sigil;
fn pub_sink(x: i64 @Public) -> i64 @Public {
    return x;
}
pub fn reach(s: Option<i64> @Secret) -> Option<i64> @Secret {
    let v: i64 @Secret = s?;
    let k: i64 @Secret = pub_sink(7);
    return Some(v + k);
}
"#,
        r#"module sigil;
fn pub_sink(x: i64 @Public) -> i64 @Public {
    return x;
}
pub fn reach(s: Option<i64> @Secret) -> Option<i64> @Secret {
    let mut v: i64 @Secret = 0;
    match s {
        Some(t) => { v = t; },
        None => { return None; },
    }
    let k: i64 @Secret = pub_sink(7);
    return Some(v + k);
}
"#,
        &["T001"],
    );
}

/// Testing a @SecretCT operand's tag is secret-dependent dispatch, refused before the pc can
/// hold @SecretCT, as the `match` it abbreviates is (until FG-1 only the formal gate refused it,
/// as an internal error).
#[test]
fn try_on_a_secret_ct_operand_is_t023_like_its_match() {
    assert_twins(
        "fg1_ct.sigil",
        r#"module sigil;
pub fn ct(s: Option<i64> @SecretCT) -> Option<i64> @SecretCT {
    let v: i64 @SecretCT = s?;
    return Some(v);
}
"#,
        r#"module sigil;
pub fn ct(s: Option<i64> @SecretCT) -> Option<i64> @SecretCT {
    let mut v: i64 @SecretCT = 0;
    match s {
        Some(t) => { v = t; },
        None => { return None; },
    }
    return Some(v);
}
"#,
        &["T023"],
    );
}

/// The fence: a `?` whose operand the function may return compiles — a @Secret operand in a
/// function declared @Secret, and the everyday @Public `Option` and `Result` unwrap.
#[test]
fn try_on_a_label_its_function_may_return_compiles() {
    for (name, source) in [
        (
            "fg1_secret_fn.sigil",
            r#"module sigil;
pub fn keep(s: Option<i64> @Secret) -> Option<i64> @Secret {
    let v: i64 @Secret = s?;
    return Some(v + 1);
}
"#,
        ),
        (
            "fg1_public_option.sigil",
            r#"module sigil;
pub fn keep(o: Option<i64>) -> Option<i64> {
    let v: i64 = o?;
    return Some(v + 1);
}
"#,
        ),
        (
            "fg1_public_result.sigil",
            r#"module sigil;
pub fn keep(r: Result<i64, i64>) -> Result<i64, i64> {
    let v: i64 = r?;
    return Ok(v + 1);
}
"#,
        ),
    ] {
        assert_eq!(
            code_set(name, source),
            Vec::<String>::new(),
            "{name}: a `?` its function may return must compile\n--- source ---\n{source}"
        );
    }
}

// ── FG-1 review, round 1: the `?` exit wherever its expression is walked ────────────────────────
//
// The return sink on `?` reports into whatever sink the walk around it was given, and two walks
// threw theirs away: an assignment target's index expressions (walked for the address label only)
// and a `while` condition re-derived at the loop's fixed point. Each pair below spells the `?` in
// one of those places beside the `match` it abbreviates; the third pair is a `?` in a loop body
// with the `return` after the loop, where the loop exit puts the pre-loop continuation back, so
// only the `?`'s own return sink can refuse it.

#[test]
fn try_in_an_assignment_target_index_meets_the_return_sink_like_its_match() {
    let program = |body: &str| {
        format!(
            "module sigil;\n\
             fn classify(s: i64 @Secret) -> Option<i64> @Secret {{\n\
             \x20   if s == 65 {{ return None; }} else {{ return Some(0); }}\n}}\n\
             pub fn leak(s: i64 @Secret) -> Option<i64> {{\n\
             \x20   let mut a: [i64; 2] = [0, 0];\n\
             \x20   let mut i: i64 = 0;\n\
             \x20   while i < 1 {{\n{body}\
             \x20       i = i + 1;\n\
             \x20   }}\n\
             \x20   return Some(1);\n}}\n"
        )
    };
    assert_twins(
        "fg1_place_index.sigil",
        &program("        a[classify(s)?] = 1;\n"),
        &program(
            "        let mut k: i64 @Secret = 0;\n\
             \x20       match classify(s) {\n\
             \x20           Some(t) => { k = t; },\n\
             \x20           None => { return None; },\n\
             \x20       }\n\
             \x20       a[k] = 1;\n",
        ),
        &["T001"],
    );
}

#[test]
fn try_in_a_while_condition_meets_the_return_sink_at_the_fixed_point_like_its_match() {
    assert_twins(
        "fg1_while_guard.sigil",
        r#"module sigil;
pub fn leak(s: i64 @Secret) -> Option<i64> {
    let mut o: Option<i64> = Some(1);
    let mut i: i64 = 0;
    while i < o? {
        o = Some(s);
        i = i + 1;
    }
    return Some(0);
}
"#,
        r#"module sigil;
pub fn leak(s: i64 @Secret) -> Option<i64> {
    let mut o: Option<i64> = Some(1);
    let mut i: i64 = 0;
    let mut go: bool = true;
    while go {
        let mut t: i64 = 0;
        match o {
            Some(v) => { t = v; },
            None => { return None; },
        }
        if i < t { o = Some(s); i = i + 1; } else { go = false; }
    }
    return Some(0);
}
"#,
        &["T001"],
    );
}

#[test]
fn try_in_a_loop_body_is_refused_by_its_own_return_sink_like_its_match() {
    assert_twins(
        "fg1_loop_sink.sigil",
        r#"module sigil;
pub fn leak(s: Option<i64> @Secret, n: i64) -> Option<i64> {
    let mut i: i64 = 0;
    while i < n {
        let v: i64 @Secret = s?;
        i = i + 1;
    }
    return Some(0);
}
"#,
        r#"module sigil;
pub fn leak(s: Option<i64> @Secret, n: i64) -> Option<i64> {
    let mut i: i64 = 0;
    while i < n {
        let mut v: i64 @Secret = 0;
        match s {
            Some(t) => { v = t; },
            None => { return None; },
        }
        i = i + 1;
    }
    return Some(0);
}
"#,
        &["T001"],
    );
}

/// The boundary of the head-guard rule above: a guard WITHOUT a `?` keeps its entry evaluation's
/// diagnostics, so a sink in it that only loop-carried taint reaches (here `x` turns @Secret in
/// the body, and the guard hands it to a @Public parameter) is not a taint diagnostic; the
/// kernel's taint graph, which sees the guard at the loop head, refuses it, fail-closed, as I013
/// during the dual-gate rollout (as `production_v9_rejects_actor_send_in_secret_loop_header`
/// pins for a send). Pinned so the refusal stays enforced until the taint pass reports it.
#[test]
fn a_guard_sink_only_loop_carried_taint_reaches_stays_the_kernels_i013() {
    let source = r#"module sigil;
fn pub_sink(x: i64 @Public) -> i64 @Public {
    return x;
}
pub fn f(s: i64 @Secret) -> i64 {
    let mut x: i64 = 0;
    while pub_sink(x) < 10 {
        x = s;
    }
    return 0;
}
"#;
    assert_eq!(
        code_set("fg1_guard_without_try.sigil", source),
        ["I013"],
        "exact code set\n--- source ---\n{source}"
    );
}

/// Production's side of the shadow rows in `sh_taint_try_reports_a_discarded_walk_like_production`
/// (sigil-runtime's taint differential, whose bare oracle cannot type-check `Option`, an ambient
/// stdlib type): the same five programs, each with its exact code set through the whole pipeline.
/// A walk whose diagnostics this pass otherwise discards reports them once it checked a `?`, since
/// that exit's return sink is seen nowhere else: a @SecretCT `?` operand in an assignment target's
/// index is T023, a @Public one beside a @Secret argument to a @Public parameter is that
/// argument's T001, and so is a `while` guard holding a @Public `?` whose sink only loop-carried
/// taint reaches. Without the `?` both walks stay discarded and the kernel refuses the programs,
/// as I013, the boundary the test above pins on its own program.
#[test]
fn try_makes_a_discarded_walk_report_its_diagnostics() {
    const SINK: &str = "fn pub_sink(x: i64 @Public) -> i64 @Public {\n    return x;\n}\n";
    for (label, body, expected) in [
        (
            "a @SecretCT `?` operand in an assignment target's index",
            "fn f(s: Option<i64> @SecretCT) -> Option<i64> {\n    let mut a: [i64; 2] = [0, 0];\n    a[s?] = 1;\n    return Some(0);\n}\n",
            &["T023"][..],
        ),
        (
            "a @Public `?` beside a @Secret sink argument in an assignment target's index",
            "fn f(s: i64 @Secret, o: Option<i64>) -> Option<i64> {\n    let mut a: [i64; 4] = [0, 0, 0, 0];\n    a[pub_sink(s) + o?] = 1;\n    return Some(0);\n}\n",
            &["T001"][..],
        ),
        (
            "the same index without the `?` (the fence)",
            "fn f(s: i64 @Secret, o: Option<i64>) -> Option<i64> {\n    let mut a: [i64; 4] = [0, 0, 0, 0];\n    a[pub_sink(s)] = 1;\n    return Some(0);\n}\n",
            &["I013"][..],
        ),
        (
            "a `while` guard holding a @Public `?`, its sink reached only through the loop",
            "fn f(s: i64 @Secret, o: Option<i64>) -> Option<i64> {\n    let mut x: i64 = 0;\n    while pub_sink(x) < o? {\n        x = s;\n    }\n    return Some(0);\n}\n",
            &["T001"][..],
        ),
        (
            "the same guard without the `?` (the fence)",
            "fn f(s: i64 @Secret, o: Option<i64>) -> Option<i64> {\n    let mut x: i64 = 0;\n    while pub_sink(x) < 10 {\n        x = s;\n    }\n    return Some(0);\n}\n",
            &["I013"][..],
        ),
    ] {
        let source = format!("module ext;\n{SINK}{body}");
        assert_eq!(
            code_set("fg1_discarded_walk.sigil", &source),
            expected,
            "{label}: exact code set\n--- source ---\n{source}"
        );
    }
}

// ── A function exit inside a LOOP (W8, found widening FG-1) ─────────────────────────────────────
//
// A `return` or a `?` inside a loop body leaves the function, so the code after the loop — and the
// next iteration — runs only when no earlier iteration left. Until W8 the loop arms put the
// pre-loop continuation back at the loop exit and started every fixpoint pass from it, so a
// @Public sink after (or at the top of) the loop did not see the label that controlled the exit:
// the `?` form compiled, and its spelled-out twin was refused only by the formal gate, as an
// internal error (I013). A `break` is not a function exit: the code after the loop runs either
// way, which is the fence below; but the loop's next iteration runs only when no earlier one broke
// (F2, T2 review 1), which is `a_break_reaches_the_next_iteration`.

const PUB_SINK: &str = "fn pub_sink(x: i64 @Public) -> i64 @Public {\n    return x;\n}\n";

/// The `?` form, its explicit `match` twin, and a plain `return` under an `if`, each inside a
/// `while`: a @Public sink after the loop learns whether an iteration returned.
#[test]
fn a_function_exit_inside_a_loop_reaches_the_code_after_the_loop() {
    for (name, body) in [
        (
            "w8_try.sigil",
            "pub fn reach(s: Option<i64> @Secret, n: i64) -> Option<i64> @Secret {\n\
             \x20   let mut i: i64 = 0;\n\
             \x20   while i < n {\n\
             \x20       let v: i64 @Secret = s?;\n\
             \x20       i = i + 1;\n\
             \x20   }\n\
             \x20   let k: i64 = pub_sink(7);\n\
             \x20   return Some(k);\n}\n",
        ),
        (
            "w8_match.sigil",
            "pub fn reach(s: Option<i64> @Secret, n: i64) -> Option<i64> @Secret {\n\
             \x20   let mut i: i64 = 0;\n\
             \x20   while i < n {\n\
             \x20       match s {\n\
             \x20           Some(t) => { i = i + 1; },\n\
             \x20           None => { return None; },\n\
             \x20       }\n\
             \x20   }\n\
             \x20   let k: i64 = pub_sink(7);\n\
             \x20   return Some(k);\n}\n",
        ),
        (
            "w8_return.sigil",
            "pub fn reach(s: bool @Secret, n: i64) -> i64 @Secret {\n\
             \x20   let mut i: i64 = 0;\n\
             \x20   while i < n {\n\
             \x20       if s { return 0; } else { }\n\
             \x20       i = i + 1;\n\
             \x20   }\n\
             \x20   let k: i64 = pub_sink(7);\n\
             \x20   return k;\n}\n",
        ),
    ] {
        let source = format!("module sigil;\n{PUB_SINK}{body}");
        assert_eq!(
            code_set(name, &source),
            ["T001"],
            "{name}: exact code set\n--- source ---\n{source}"
        );
    }
}

/// The back-edge: the next iteration runs only when this one did not return, so a @Public sink at
/// the top of the body learns it too (a `for` loop's trip count is fixed at entry, so no binding
/// carries the exit's label around the loop).
#[test]
fn a_function_exit_inside_a_loop_reaches_the_next_iteration() {
    let source = format!(
        "module sigil;\n{PUB_SINK}\
         pub fn scan(s: bool @Secret) -> i64 @Secret {{\n\
         \x20   for i in 0..2 {{\n\
         \x20       let k: i64 @Secret = pub_sink(7);\n\
         \x20       if s {{ return 0; }} else {{ }}\n\
         \x20   }}\n\
         \x20   return 1;\n}}\n"
    );
    assert_eq!(
        code_set("w8_back_edge.sigil", &source),
        ["T001"],
        "exact code set\n--- source ---\n{source}"
    );
}

/// The same exit in a `for` over an array (T2 review 1, F3): the `for x in <iterable>` arm raises
/// the code after the loop by the label that controlled a `return` inside it, as the `while` and
/// range arms do; under a @Public condition it raises nothing.
#[test]
fn a_function_exit_inside_a_for_over_an_array_reaches_the_code_after_it() {
    for (name, guard, expected) in [
        ("w8_for_in.sigil", "s > 0", &["T001"][..]),
        ("w8_for_in_public.sigil", "p > 0", &[][..]),
    ] {
        let source = format!(
            "module sigil;\n{PUB_SINK}\
             pub fn reach(s: i64 @Secret, p: i64, arr: [i64; 3]) -> i64 @Secret {{\n\
             \x20   for x in arr {{\n\
             \x20       if {guard} {{ return 0; }} else {{ }}\n\
             \x20   }}\n\
             \x20   let k: i64 = pub_sink(7);\n\
             \x20   return k;\n}}\n"
        );
        assert_eq!(
            code_set(name, &source),
            expected,
            "{name}: exact code set\n--- source ---\n{source}"
        );
    }
}

/// A `break` under a @Secret condition (T2 review 1, F2, W8's sibling) leaves the loop, so the
/// loop's NEXT iteration runs only when no earlier one broke. A @Public sink at the top of the
/// body, and a counter the body raises that a @Public function returns, learn whether an
/// iteration broke: each is T001, where the taint pass accepted both and only the kernel refused
/// them, as I013. Under a @Public condition the `break` raises nothing; the code after the loop
/// runs either way (the fence below).
#[test]
fn a_break_reaches_the_next_iteration() {
    for (name, guard, expected) in [("brk", "s", &["T001"][..]), ("brk_public", "p", &[][..])] {
        for (shape, program) in [
            (
                "next",
                format!(
                    "pub fn scan(s: bool @Secret, p: bool) -> i64 @Secret {{\n\
                     \x20   for i in 0..2 {{\n\
                     \x20       let k: i64 @Secret = pub_sink(7);\n\
                     \x20       if {guard} {{ break; }} else {{ }}\n\
                     \x20   }}\n\
                     \x20   return 1;\n}}\n"
                ),
            ),
            (
                "count",
                format!(
                    "pub fn count(s: bool @Secret, p: bool) -> i64 {{\n\
                     \x20   let mut n: i64 = 0;\n\
                     \x20   for i in 0..10 {{\n\
                     \x20       n = n + 1;\n\
                     \x20       if {guard} {{ break; }} else {{ }}\n\
                     \x20   }}\n\
                     \x20   return n;\n}}\n"
                ),
            ),
        ] {
            let source = format!("module sigil;\n{PUB_SINK}{program}");
            assert_eq!(
                code_set(&format!("{name}_{shape}.sigil"), &source),
                expected,
                "{name}_{shape}: exact code set\n--- source ---\n{source}"
            );
        }
    }
}

/// The fences: a `break` under a @Secret condition leaves the loop, not the function, so the code
/// after the loop runs either way; and a `?` whose operand is @Public raises nothing.
#[test]
fn a_break_or_a_public_exit_inside_a_loop_compiles() {
    for (name, body) in [
        (
            "w8_break.sigil",
            "pub fn ok(s: bool @Secret) -> i64 {\n\
             \x20   for i in 0..3 {\n\
             \x20       if s { break; } else { }\n\
             \x20   }\n\
             \x20   let k: i64 = pub_sink(7);\n\
             \x20   return k;\n}\n",
        ),
        (
            "w8_public_try.sigil",
            "pub fn ok(o: Option<i64>) -> Option<i64> {\n\
             \x20   for i in 0..3 {\n\
             \x20       let v: i64 = o?;\n\
             \x20   }\n\
             \x20   let k: i64 = pub_sink(7);\n\
             \x20   return Some(k);\n}\n",
        ),
    ] {
        let source = format!("module sigil;\n{PUB_SINK}{body}");
        assert_eq!(
            code_set(name, &source),
            Vec::<String>::new(),
            "{name}: must compile\n--- source ---\n{source}"
        );
    }
}
