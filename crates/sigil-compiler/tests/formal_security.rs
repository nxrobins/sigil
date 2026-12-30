#[cfg(feature = "solver")]
use sigil_compiler::diagnostics::Severity;
use sigil_compiler::{
    CompileOptions, compile_named_module, compile_project, formal::CSIR_MODEL_VERSION,
    source::SourceFile,
};
use sigil_test_utils::snapshot::wat_of;

const SOURCE: &str = r#"
module formal_gate;
cap type Fuel {}
entry actor Main {
    state { fuel: Fuel }
    on Start() -> i64 {
        if true { return 1; } else { return 0; }
    }
}
"#;

#[test]
fn every_successful_compilation_has_fresh_formal_evidence() {
    let compilation = compile_named_module("formal_gate.sigil", SOURCE).expect("source compiles");
    let report = &compilation.formal_security_report;
    assert_eq!(CSIR_MODEL_VERSION, 9);
    assert_eq!(report.model_version, CSIR_MODEL_VERSION);
    assert_eq!(report.csir_fingerprint.len(), 64);
    assert_eq!(report.checker_source_fingerprint.len(), 64);
    assert!(report.checked_functions > 0);
    assert_eq!(
        report.checked_functions,
        compilation.air.functions.len() as u64,
        "the report's function count must come from the mandatory semantic AIR section"
    );
    assert!(report.checked_nodes >= report.checked_functions);
    assert!(
        report.checked_ct_operations >= 2,
        "the `if` must produce both the constructor census node and a verifier-derived graph CT use"
    );
    assert!(
        report.checked_flows > report.checked_functions,
        "the report must count verifier-owned flow edges/sinks, not only function records"
    );
}

#[test]
fn semantic_literal_payload_changes_the_csir_fingerprint() {
    let first = compile_named_module(
        "semantic_literal.sigil",
        "module semantic_literal; fn answer() -> i64 { return 41; }",
    )
    .expect("first literal compiles");
    let second = compile_named_module(
        "semantic_literal.sigil",
        "module semantic_literal; fn answer() -> i64 { return 42; }",
    )
    .expect("second literal compiles");
    assert_ne!(
        first.formal_security_report.csir_fingerprint,
        second.formal_security_report.csir_fingerprint,
        "resolved semantic literals must be certificate-bound"
    );
}

#[test]
fn v8_preserves_range_and_match_policy_classes_through_air() {
    compile_named_module(
        "semantic_range.sigil",
        r#"
module semantic_range;
fn sum_to(n: i64) -> i64 {
    let mut acc = 0;
    for i in 0..n { acc = acc + i; }
    return acc;
}
"#,
    )
    .expect("range control must retain its T022 policy class through AIR and CSIR v8");

    compile_named_module(
        "semantic_match.sigil",
        r#"
module semantic_match;
fn pick(x: i64) -> i64 {
    match x {
        0 => { return 1; },
        _ => { return 2; },
    }
}
"#,
    )
    .expect("match dispatch must retain its T023 policy class through AIR and CSIR v8");

    compile_named_module(
        "semantic_guarded_match.sigil",
        r#"
module semantic_guarded_match;
enum Choice { A, B }
fn pick(x: Choice, n: i64) -> i64 {
    match x {
        Choice::A if n > 0 => { return 1; },
        _ => { return 2; },
    }
}
"#,
    )
    .expect("match guards must retain branch policy without annotating catch-all jumps");
}

#[test]
fn v8_accepts_the_two_stage_release_chain() {
    compile_named_module(
        "semantic_release.sigil",
        r#"
module semantic_release;
cap type DeclassifyCT {}
cap type Declassify {}
fn release(s: i64 @SecretCT, c: DeclassifyCT, d: Declassify) -> i64 @Public {
    let mid: i64 @Secret = declassify_ct(s, c);
    return declassify(mid, d);
}
"#,
    )
    .expect("both release stages must survive AIR and satisfy the semantic v8 verifier");
}

#[test]
fn v8_records_zero_argument_ffi_as_an_explicit_empty_policy_window() {
    compile_named_module(
        "time.sigil",
        include_str!("../../../stdlib/sigil/time.sigil"),
    )
    .expect("a zero-argument FFI call must carry an explicit empty T027 policy record");
}

#[test]
fn v8_accepts_only_declared_public_or_ct_sources_for_direct_ct_promotion() {
    compile_named_module(
        "semantic_ct_source.sigil",
        r#"
module semantic_ct_source;
fn promote(x: i64 @Public) -> i64 @SecretCT {
    let y: i64 @SecretCT = x;
    return y;
}
fn preserve(x: i64 @SecretCT) -> i64 @SecretCT { return x; }
"#,
    )
    .expect("Public→SecretCT and SecretCT→SecretCT direct sources must carry T030 evidence");
}

#[test]
fn formal_report_and_csir_fingerprint_are_deterministic() {
    let first = compile_named_module("formal_gate.sigil", SOURCE).expect("first compile succeeds");
    let second =
        compile_named_module("formal_gate.sigil", SOURCE).expect("second compile succeeds");
    assert_eq!(first.formal_security_report, second.formal_security_report);
}

#[test]
fn formal_report_is_deterministic_across_multifile_input_order() {
    let math = || {
        SourceFile::new(
            "math.sigil",
            "module math;\npub fn add(a: i64, b: i64) -> i64 { return a + b; }\n",
        )
    };
    let main = || {
        SourceFile::new(
            "main.sigil",
            "module main;\nuse sigil::math;\npub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { return math::add(1, 2); }\n",
        )
    };
    let first = compile_project(vec![math(), main()], None, CompileOptions::default())
        .expect("ordered project compiles");
    let reversed = compile_project(vec![main(), math()], None, CompileOptions::default())
        .expect("reversed project compiles");
    assert_eq!(
        first.formal_security_report,
        reversed.formal_security_report
    );
}

#[test]
fn exclusive_branches_may_each_consume_the_same_capability() {
    let source = r#"
module formal_affine_branch;
cap type Fuel { burn }
fn spend(fuel: Fuel) -> i64 { return 1; }
fn choose(fuel: Fuel, take_left: bool) -> i64 {
    if take_left {
        let left: i64 = spend(fuel);
    } else {
        let right: i64 = spend(fuel);
    }
    return 0;
}
"#;
    compile_named_module("formal_affine_branch.sigil", source)
        .expect("mutually exclusive capability consumption must compile");
}

#[test]
fn use_after_a_may_consume_join_keeps_the_source_level_o001() {
    let source = r#"
module formal_affine_join;
cap type Fuel { burn }
fn spend(fuel: Fuel) -> i64 { return 1; }
fn reuse(fuel: Fuel, take_left: bool) -> i64 {
    if take_left {
        let left: i64 = spend(fuel);
    } else {
        let right: i64 = 0;
    }
    return spend(fuel);
}
"#;
    let error = compile_named_module("formal_affine_join.sigil", source)
        .expect_err("may-consumed capability must not be usable after the join");
    let codes: Vec<&str> = error
        .diagnostics()
        .iter()
        .map(|diagnostic| diagnostic.code().as_str())
        .collect();
    assert!(codes.contains(&"O001"), "expected O001, got {codes:?}");
    assert!(!codes.contains(&"I013"), "formal gate preempted O001");
}

#[test]
fn loop_backedge_consumption_keeps_the_source_level_o001() {
    let source = r#"
module formal_affine_loop;
cap type Fuel { burn }
fn spend(fuel: Fuel) -> i64 { return 1; }
fn repeat(fuel: Fuel, keep_going: bool) -> i64 {
    while keep_going {
        let used: i64 = spend(fuel);
    }
    return 0;
}
"#;
    let error = compile_named_module("formal_affine_loop.sigil", source)
        .expect_err("a loop back-edge must not make one capability reusable");
    let codes: Vec<&str> = error
        .diagnostics()
        .iter()
        .map(|diagnostic| diagnostic.code().as_str())
        .collect();
    assert!(codes.contains(&"O001"), "expected O001, got {codes:?}");
    assert!(!codes.contains(&"I013"), "formal gate preempted O001");
}

#[test]
fn break_consumption_reaches_the_post_loop_ownership_join() {
    let source = r#"
module formal_affine_break;
cap type Fuel { burn }
fn spend(fuel: Fuel) -> i64 { return 1; }
fn reuse(fuel: Fuel, stop: bool) -> i64 {
    while stop {
        let used: i64 = spend(fuel);
        break;
    }
    return spend(fuel);
}
"#;
    let error = compile_named_module("formal_affine_break.sigil", source)
        .expect_err("break-path consumption must make the post-loop use invalid");
    let codes: Vec<&str> = error
        .diagnostics()
        .iter()
        .map(|diagnostic| diagnostic.code().as_str())
        .collect();
    assert!(codes.contains(&"O001"), "expected O001, got {codes:?}");
    assert!(!codes.contains(&"I013"), "formal gate preempted O001");
}

fn diagnostic_codes(source: &str) -> Vec<String> {
    compile_named_module("quantity_taint.sigil", source)
        .expect_err("quantity taint policy must reject this program")
        .diagnostics()
        .iter()
        .map(|diagnostic| diagnostic.code().as_str().to_owned())
        .collect()
}

#[test]
fn secret_split_amount_keeps_the_source_level_t001() {
    let codes = diagnostic_codes(
        r#"
module quantity_taint;
cap type Fuel {}
fn go(fuel: Fuel, amount: i64 @Secret) -> i64 {
    let child: Fuel = fuel.split(amount);
    return 0;
}
"#,
    );
    assert!(codes.iter().any(|code| code == "T001"), "got {codes:?}");
    assert!(!codes.iter().any(|code| code == "I013"), "got {codes:?}");
}

#[test]
fn secret_ct_draw_amount_keeps_the_source_level_t027() {
    let codes = diagnostic_codes(
        r#"
module quantity_taint;
cap type Fuel {}
fn go(fuel: Fuel, amount: i64 @SecretCT) -> i64 {
    let child: Fuel = fuel.draw(amount);
    return 0;
}
"#,
    );
    assert!(codes.iter().any(|code| code == "T027"), "got {codes:?}");
    assert!(!codes.iter().any(|code| code == "I013"), "got {codes:?}");
}

#[test]
fn public_amount_under_secret_pc_keeps_the_source_level_t001() {
    let codes = diagnostic_codes(
        r#"
module quantity_taint;
cap type Fuel {}
fn go(fuel: Fuel, amount: i64, secret: bool @Secret) -> i64 {
    if secret {
        let child: Fuel = fuel.split(amount);
    }
    return 0;
}
"#,
    );
    assert!(codes.iter().any(|code| code == "T001"), "got {codes:?}");
    assert!(!codes.iter().any(|code| code == "I013"), "got {codes:?}");
}

/// A Public amount the prover cannot bound (here a parameter) compiles in every lane, and the
/// emitted wasm carries the unconditional signed guard that traps a negative value at runtime.
/// A negative LITERAL is the other case: since BUG-4 grounded literal amounts in the QF_LIA fuel
/// family, a solver-enabled build rejects it at compile time (next test); a solver-off build
/// still relies on this guard. Author decision 2026-10-01: compile-time rejection of negative
/// literal amounts is the intended behaviour (docs/specs/forge-fuel-enforcement.md, item 1).
#[test]
fn negative_public_amount_compiles_with_an_unconditional_signed_wasm_guard() {
    let compilation = compile_named_module(
        "negative_quantity.sigil",
        r#"
module negative_quantity;
cap type Fuel {}
fn go(fuel: Fuel, amount: i64) -> i64 {
    let child: Fuel = fuel.split(amount);
    return 0;
}
"#,
    )
    .expect("a Public amount the prover cannot bound is a guarded runtime trap, not a compile-time rejection");
    let wat = wat_of(&compilation.wasm_inner);
    assert!(wat.contains("i64.lt_s"), "signed guard absent:\n{wat}");
    assert!(wat.contains("unreachable"), "guard trap absent:\n{wat}");
}

/// Solver lane only: a negative literal amount is grounded (`split_amount == -1`) and contradicts
/// the family's `split_amount >= 0`, so the pipeline rejects with exactly C002 and never reaches
/// the runtime guard. Without the solver feature the Z3 verifier does not run and the test above
/// is the whole story, which is why this one is feature-gated rather than a sibling assertion.
#[cfg(feature = "solver")]
#[test]
fn negative_public_literal_amount_is_rejected_at_compile_time_in_the_solver_lane() {
    let err = compile_named_module(
        "negative_quantity.sigil",
        r#"
module negative_quantity;
cap type Fuel {}
fn go(fuel: Fuel) -> i64 {
    let child: Fuel = fuel.split(-1);
    return 0;
}
"#,
    )
    .expect_err("a negative literal amount must fail compilation in the solver lane");
    let mut codes: Vec<String> = err
        .diagnostics()
        .iter()
        .filter(|diagnostic| diagnostic.severity() == Severity::Error)
        .map(|diagnostic| diagnostic.code().as_str().to_owned())
        .collect();
    codes.sort();
    codes.dedup();
    assert_eq!(codes, vec!["C002".to_string()], "got {codes:?}");
}

// ── Round 10 (M6 ADDRESS LABEL), the formal side: typed buffers carry their
// PAYLOAD label, as records do, and every producer of a `@SecretCT`-contracted
// value carries the CT-source class. Each accept below was an I013 on main at
// 795bbb38 (detail 25 for the arrays, detail 8 for the loop and the width
// conversion); the two refusals pinned OPEN are the kernel's bounds-check trap
// on a length it reads at the payload label. ──

/// A typed array's label is its PAYLOAD — `[i64; 4] @SecretCT` says what the
/// elements hold, not where they are — so the dynamic-access T025 class keeps
/// an empty selection window for an aggregate base (`AirDynamicBase::
/// Aggregate`, as `LoadField`/`StoreField` always had) and the T024 class
/// selects the index. Until round 10 the base was selected and no element of a
/// `@SecretCT` array could be read at all: I013 detail 25 on `a[1]`.
#[test]
fn v9_reads_and_writes_a_secret_ct_array_at_proven_indices() {
    compile_named_module(
        "secret_ct_array.sigil",
        r#"
module secret_ct_array;
fn first(a: [i64; 4] @SecretCT) -> i64 @SecretCT {
    return a[0];
}
fn add4(a: [i64; 4] @SecretCT, b: [i64; 4] @SecretCT) -> [i64; 4] @SecretCT {
    return [a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3]];
}
fn f(s: i64 @SecretCT) -> i64 @SecretCT {
    let mut a: [i64; 4] @SecretCT = [s, s, s, s];
    a[1] = s + 1;
    let y: [i64; 4] @SecretCT = add4(a, a);
    return first(y) + a[1];
}
"#,
    )
    .expect(
        "a @SecretCT array's label is its payload: a proven-index access is an ordinary address",
    );
}

/// A `@SecretCT` local reassigned inside a loop: its phi is a projection into
/// a `@SecretCT`-contracted value, and the kernel asks it for the CT-source
/// class as it asks an assignment (`semanticInstructionNeedsCtSource`). Until
/// round 10 the projection queued none, so every such loop — the shape every
/// constant-time loop has — was refused as a malformed record (I013 detail 8).
#[test]
fn v9_accepts_a_secret_ct_local_carried_around_a_loop() {
    compile_named_module(
        "secret_ct_loop.sigil",
        r#"
module secret_ct_loop;
fn f(s: i64 @SecretCT) -> i64 @SecretCT {
    let mut acc: i64 @SecretCT = s;
    let mut i: i64 @Public = 0;
    while i < 4 {
        acc = acc + 3;
        i += 1;
    }
    return acc;
}
"#,
    )
    .expect("a loop-carried @SecretCT value carries the CT-source class on its phi");
}

/// The same class on every other producer of a `@SecretCT`-contracted value —
/// here a width conversion, a projection in the kernel's op set, bound at a
/// `@SecretCT` declaration. I013 detail 8 on main at 795bbb38.
#[test]
fn v9_accepts_a_secret_ct_width_conversion() {
    compile_named_module(
        "secret_ct_widen.sigil",
        r#"
module secret_ct_widen;
fn f(x: i32 @SecretCT) -> i64 @SecretCT {
    let y: i64 @SecretCT = x.as_i64();
    return y + 1;
}
"#,
    )
    .expect("a projection into a @SecretCT-contracted value carries the CT-source class");
}

/// CT016 on the class the phi now carries: a plain `@Secret` source assigned
/// into the loop-carried `@SecretCT` local is refused by the kernel (I013
/// detail 30 — the CT-source violation) and by nothing earlier: the taint
/// pass checks CT016 at declarations, returns and arguments, and the join
/// after the loop reads the local as `@SecretCT` again. A worse message than
/// T030, not an accept.
#[test]
fn secret_source_assigned_into_a_secret_ct_loop_local_is_refused_by_the_kernel() {
    let codes = diagnostic_codes(
        r#"
module quantity_taint;
fn f(s: i64 @SecretCT, t: i64 @Secret) -> i64 @SecretCT {
    let mut acc: i64 @SecretCT = s;
    let mut i: i64 @Public = 0;
    while i < 4 {
        acc = t;
        i += 1;
    }
    return acc;
}
"#,
    );
    assert_eq!(
        codes,
        vec!["I013"],
        "the kernel's CT-source class is the only refusal"
    );
}

/// A `@SecretCT` array indexed by a VARIABLE (round 11). The bounds check
/// loaded the array's length THROUGH the array (`index_base_and_bounds`), the
/// kernel labelled that load with the array's payload label, and the check's
/// trap branched on it (I013 detail 30, the raw-`@SecretCT` trap rule) — the
/// round-10 pin `secret_ct_array_indexed_by_a_variable_is_refused_by_the_
/// kernels_bounds_trap_is_open`. A `[i64; N]`'s length is the constant `N`,
/// which the lowering now emits for the check (as `lower_slice_expr` always
/// did for a whole-array borrow), so the trap is a public branch: the read,
/// the write and the indexed loop over limbs — the constant-time shape that
/// had to be unrolled — verify. The self-hosted emitter mirrors the constant
/// (`cv_index_check`, claim 54; the round's seed succession).
#[test]
fn v9_reads_and_writes_a_secret_ct_array_at_a_variable_index() {
    compile_named_module(
        "secret_ct_array_variable_index.sigil",
        r#"
module secret_ct_array_variable_index;
fn f(s: i64 @SecretCT, i: i64 @Public) -> i64 @SecretCT {
    let a: [i64; 4] @SecretCT = [s, s, s, s];
    return a[i];
}
fn g(s: i64 @SecretCT, i: i64 @Public) -> i64 @SecretCT {
    let mut a: [i64; 4] @SecretCT = [s, s, s, s];
    a[i] = s + 1;
    return a[i];
}
fn sum(a: [i64; 4] @SecretCT) -> i64 @SecretCT {
    let mut acc: i64 @SecretCT = a[0];
    let mut i: i64 @Public = 1;
    while i < 4 {
        acc = acc + a[i];
        i += 1;
    }
    return acc;
}
"#,
    )
    .expect("a @SecretCT array's bounds check reads the constant N, so a variable index is a public branch");
}

/// The accept's reject twin: the INDEX is still what CT005 guards. A
/// `@SecretCT` index into a `@SecretCT` array is T024 at the taint pass, as
/// into a public one (`ct005_index_by_secret_ct_rejected`), and the constant
/// length changes nothing about it.
#[test]
fn secret_ct_array_indexed_by_a_secret_ct_variable_is_t024() {
    let codes = diagnostic_codes(
        r#"
module quantity_taint;
fn f(s: i64 @SecretCT, i: i64 @SecretCT) -> i64 @SecretCT {
    let a: [i64; 4] @SecretCT = [s, s, s, s];
    return a[i];
}
"#,
    );
    assert_eq!(
        codes,
        vec!["T024"],
        "the index is the secret-dependent address"
    );
}

/// The indexed loop's twin: a for-in OVER a `@SecretCT` array is CT003 at the
/// taint pass (T022, "secret-dependent iteration"), a policy rule older than
/// this round and untouched by it — the constant length changes what the
/// kernel sees, not what the taint pass admits. A constant-time loop over
/// limbs indexes the array (`sum` above); it does not iterate it.
#[test]
fn for_in_over_a_secret_ct_array_is_t022_at_the_taint_pass() {
    let codes = diagnostic_codes(
        r#"
module quantity_taint;
fn sum(a: [i64; 4] @SecretCT) -> i64 @SecretCT {
    let mut acc: i64 @SecretCT = a[0];
    for x in a {
        acc = acc + x;
    }
    return acc;
}
"#,
    );
    assert_eq!(
        codes,
        vec!["T022"],
        "the taint pass refuses the iteration itself"
    );
}

/// OPEN, pinned exact: the slice twin. A `@SecretCT` slice's length is
/// DYNAMIC — a runtime value in its fat-pointer header, read at the payload
/// label — so every index into it meets the trap, public bounds or not. Round
/// 11 emits an ARRAY's constant length for the check; a slice has no constant
/// to emit, and a per-field label on the slice header, or a public length
/// witness, is a kernel-model question this pin stays open on.
#[test]
fn secret_ct_slice_indexed_is_refused_by_the_kernels_bounds_trap_is_open() {
    let error = compile_named_module(
        "secret_ct_slice_index.sigil",
        r#"
module secret_ct_slice_index;
fn f(s: i64 @SecretCT) -> i64 @SecretCT {
    let a: [i64; 8] @SecretCT = [s, s, s, s, s, s, s, s];
    let sl: &[i64] @SecretCT = &a[2..6];
    return sl[1];
}
"#,
    )
    .expect_err("a @SecretCT slice's length is read at the payload label");
    let codes: Vec<&str> = error
        .diagnostics()
        .iter()
        .map(|d| d.code().as_str())
        .collect();
    assert_eq!(
        codes,
        vec!["I013"],
        "the taint pass is clean; only the kernel refuses"
    );
    assert!(
        error.diagnostics()[0].message().contains("detail=30"),
        "the refusal is the bounds-check trap: {}",
        error.diagnostics()[0].message()
    );
}

/// FG-1 (the 2026-11-10 audit), the kernel's half. The retained typed-AST taint graph projected
/// `x?` as its operand's cell alone, so the Lean kernel accepted a `?` that returns a @Secret
/// operand from a function declared @Public — the Rust gate's twin hole — while it refused the
/// explicit `match` with a `return` arm that `?` abbreviates. The production pipeline stops at the
/// Rust gate's T001 first, so the kernel is driven here directly, on the type-checked program the
/// taint pass never saw: the sugared form and its explicit spelling are refused alike, and a `?`
/// the function may return is accepted.
#[test]
fn try_early_return_is_a_kernel_return_sink_like_its_match() {
    // The project path's front end, minus the taint pass: the ambient `option` module and the
    // fixture are parsed as separate files and their modules merged, as `compile_project` does.
    fn kernel_codes(source: &str) -> Vec<String> {
        use sigil_compiler::ambient_stdlib::{STDLIB_OPTION_PATH, STDLIB_OPTION_SOURCE};
        use sigil_compiler::span::SourceId;
        let mut modules = Vec::new();
        for (id, (name, text)) in [
            (STDLIB_OPTION_PATH, STDLIB_OPTION_SOURCE),
            ("fg1_kernel.sigil", source),
        ]
        .into_iter()
        .enumerate()
        {
            let file = SourceFile::new(name, text);
            let (program, parse) =
                sigil_compiler::parser::parse_with_id(&file, SourceId(id as u32));
            assert!(parse.is_empty(), "{name} parses: {parse:?}");
            modules.extend(program.modules);
        }
        let ast = sigil_compiler::ast::Program { modules };
        let resolved =
            sigil_compiler::name_resolution::resolve(&ast).expect("the fixture resolves");
        let (typed, authority, _) =
            sigil_compiler::type_check::check_with_warnings(&resolved, &CompileOptions::default())
                .expect("the fixture type-checks");
        let air = sigil_compiler::air::lower(&typed);
        let mut codes: Vec<String> = match sigil_compiler::formal::verify(&typed, &air, &authority)
        {
            Ok(_) => Vec::new(),
            Err(diagnostics) => diagnostics
                .iter()
                .map(|d| d.code().as_str().to_owned())
                .collect(),
        };
        codes.sort();
        codes.dedup();
        codes
    }
    let sugared = "module fg1_kernel;\n\
         pub fn leak(s: Option<i64> @Secret) -> Option<i64> {\n\
         \x20   let v: i64 @Secret = s?;\n\
         \x20   return Some(1);\n}\n";
    let explicit = "module fg1_kernel;\n\
         pub fn leak(s: Option<i64> @Secret) -> Option<i64> {\n\
         \x20   let mut v: i64 @Secret = 0;\n\
         \x20   match s {\n\
         \x20       Some(t) => { v = t; },\n\
         \x20       None => { return None; },\n\
         \x20   }\n\
         \x20   return Some(1);\n}\n";
    let fence = "module fg1_kernel;\n\
         pub fn keep(s: Option<i64> @Secret) -> Option<i64> @Secret {\n\
         \x20   let v: i64 @Secret = s?;\n\
         \x20   return Some(v + 1);\n}\n";
    assert_eq!(
        kernel_codes(explicit),
        ["I013"],
        "the kernel refuses the explicit spelling"
    );
    assert_eq!(
        kernel_codes(sugared),
        ["I013"],
        "the kernel must refuse the `?` that returns a @Secret operand from a @Public function"
    );
    assert_eq!(
        kernel_codes(fence),
        Vec::<String>::new(),
        "the kernel accepts a `?` whose operand its function may return"
    );
}
