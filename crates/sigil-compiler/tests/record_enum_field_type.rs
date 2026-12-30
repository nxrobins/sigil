//! Record-construction and enum-variant-construction field/payload TYPE checking.
//!
//! A record literal `R { field: value }` and an enum-variant construction
//! `E::V(value)` must validate each supplied value against the DECLARED field /
//! payload type — exactly as the function-argument path (`infer_call_expr`) does
//! via `type_compatible`. Pre-fix, the record-construction arm only special-cased
//! the integer-LITERAL-overflow case (T071) and the variant arm only checked
//! ARITY (T072); a wrong-typed non-literal value — a `bool`/`str` into an `i64`
//! field, a differently-named record into a record-typed field, a `bool` into a
//! concretely-typed enum payload slot — landed silently in the typed slot with NO
//! diagnostic, then produced a mistyped field / invalid wasm downstream. The fix
//! adds the general field-value/field-type compatibility check to both arms,
//! guarded against unresolved generics (which would ICE `type_compatible`), the
//! `IntLit`→machine-int flex, and `Type::Error` cascade.
//!
//! Later sections pin the rest of what a record or enum VALUE may be: a record
//! literal names a declared record (IR-01 class b) and gives each declared field
//! exactly once (IR-04), and `==` / `!=` compare an aggregate only where a value
//! comparison exists, and never a reference, a slice or a closure (SD-1).

use sigil_compiler::air;
use sigil_compiler::compile_tool;
use sigil_compiler::type_check::{Type, TypedExprKind, TypedStmt};

use sigil_test_utils::pipeline::compile_tool_codes as codes_of;
use sigil_test_utils::pipeline::typecheck_or_panic;

fn has(src: &str, code: &str) -> bool {
    codes_of(src).iter().any(|c| c == code)
}

/// Wrap a `tool_main` body with the given top-level declarations (records/enums).
fn wrap(decls: &str, body: &str) -> String {
    format!(
        "module tool;\n\
         {decls}\n\
         pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {{\n\
         {body}\n\
         }}\n"
    )
}

// ── Record construction: the reported repros ─────────────────────────────────

// `R { f: true }` — a bool into an i64 field. Pre-fix: silently ACCEPTED.
#[test]
fn record_bool_into_i64_field_is_t071() {
    let src = wrap(
        "record R { f: i64 }",
        "    let r = R { f: true };\n    return 0;",
    );
    assert!(
        has(&src, "T071"),
        "bool into an i64 field must be T071, got {:?}",
        codes_of(&src)
    );
}

// `R { f: "x" }` — a str into an i64 field. Pre-fix: silently ACCEPTED.
#[test]
fn record_str_into_i64_field_is_t071() {
    let src = wrap(
        "record R { f: i64 }",
        "    let r = R { f: \"x\" };\n    return 0;",
    );
    assert!(
        has(&src, "T071"),
        "str into an i64 field must be T071, got {:?}",
        codes_of(&src)
    );
}

// A differently-named record into a record-typed field — the on-branch analog of
// the reported `u256`-into-`i256` case (both are `Type::Named` mismatches, caught
// by the same `type_compatible` Named-vs-Named arm).
#[test]
fn record_wrong_named_into_named_field_is_t071() {
    let src = wrap(
        "record A { n: i64 }\n    record B { n: i64 }\n    record H { inner: A }",
        "    let b = B { n: 1 };\n    let h = H { inner: b };\n    return 0;",
    );
    assert!(
        has(&src, "T071"),
        "record `B` into a field declared `A` must be T071, got {:?}",
        codes_of(&src)
    );
}

// A concrete field of a GENERIC record (`b: i64`) is still checked — the subst
// machinery only owns the generic-parameter fields.
#[test]
fn generic_record_concrete_field_mismatch_is_t071() {
    let src = wrap(
        "record P<T> { a: T, b: i64 }",
        "    let p: P<i64> = P { a: 1, b: true };\n    return 0;",
    );
    assert!(
        has(&src, "T071"),
        "bool into the concrete `b: i64` field of `P<i64>` must be T071, got {:?}",
        codes_of(&src)
    );
}

// A generic-parameter field pinned by the annotation (`val: T` at `Wrap<i64>`) is
// rejected — and reported exactly ONCE. The pre-existing annotation-pinning fault
// owns this case; the new general check skips generic-original fields to avoid a
// duplicate T071.
#[test]
fn generic_record_pinned_field_mismatch_is_single_t071() {
    let src = wrap(
        "record Wrap<T> { val: T }",
        "    let w: Wrap<i64> = Wrap { val: true };\n    return 0;",
    );
    let n = codes_of(&src).iter().filter(|c| *c == "T071").count();
    assert_eq!(
        n,
        1,
        "annotation-pinned `val: T` = i64 given a bool must be exactly one T071, got {:?}",
        codes_of(&src)
    );
}

// ── Record construction: positive controls (no over-tightening) ──────────────

// A correctly-typed int literal into an i64 field must STILL compile.
#[test]
fn record_int_literal_into_i64_field_compiles() {
    let src = wrap(
        "record R { f: i64 }",
        "    let r = R { f: 5 };\n    return r.f;",
    );
    assert!(
        compile_tool(&src).is_ok(),
        "a correctly-typed `R {{ f: 5 }}` must compile, got {:?}",
        codes_of(&src)
    );
}

// An int literal narrows to a NARROWER field type (i32) — the IntLit→machine-int
// flex must survive the new check.
#[test]
fn record_int_literal_into_i32_field_compiles() {
    let src = wrap(
        "record R { f: i32 }",
        "    let r = R { f: 5 };\n    return 0;",
    );
    assert!(
        compile_tool(&src).is_ok(),
        "an int literal narrowing into an i32 field must compile, got {:?}",
        codes_of(&src)
    );
}

// Correctly-typed bool and str fields compile.
#[test]
fn record_correct_bool_and_str_fields_compile() {
    let src = wrap(
        "record R { flag: bool, name: str }",
        "    let r = R { flag: true, name: \"hi\" };\n    return 0;",
    );
    assert!(
        compile_tool(&src).is_ok(),
        "correctly-typed bool/str fields must compile, got {:?}",
        codes_of(&src)
    );
}

// A well-typed generic record construction compiles (no false positive from the
// generic-field screen).
#[test]
fn generic_record_correct_field_compiles() {
    let src = wrap(
        "record Wrap<T> { val: T }",
        "    let w: Wrap<i64> = Wrap { val: 5 };\n    return 0;",
    );
    assert!(
        compile_tool(&src).is_ok(),
        "a well-typed `Wrap<i64> {{ val: 5 }}` must compile, got {:?}",
        codes_of(&src)
    );
}

// ── Enum-variant construction ────────────────────────────────────────────────

// `E::V(true)` — a bool into a monomorphic enum's i64 payload slot. Pre-fix:
// silently ACCEPTED (only arity was checked).
#[test]
fn enum_bool_into_i64_payload_is_t071() {
    let src = wrap(
        "enum E { V(i64) }",
        "    let e = E::V(true);\n    return 0;",
    );
    assert!(
        has(&src, "T071"),
        "bool into an i64 enum payload must be T071, got {:?}",
        codes_of(&src)
    );
}

// A CONCRETE payload position of a GENERIC enum (`B(T, i64)`) is checked even when
// the generic position is fine.
#[test]
fn generic_enum_concrete_payload_mismatch_is_t071() {
    let src = wrap(
        "enum Both<T> { B(T, i64) }",
        "    let e: Both<i64> = Both::B(7, true);\n    return 0;",
    );
    assert!(
        has(&src, "T071"),
        "bool into the concrete `i64` payload position of `Both::B` must be T071, got {:?}",
        codes_of(&src)
    );
}

// ── Enum-variant construction: positive controls ────────────────────────────

// `E::V(5)` — a correctly-typed int literal payload compiles.
#[test]
fn enum_int_literal_payload_compiles() {
    let src = wrap("enum E { V(i64) }", "    let e = E::V(5);\n    return 0;");
    assert!(
        compile_tool(&src).is_ok(),
        "a correctly-typed `E::V(5)` must compile, got {:?}",
        codes_of(&src)
    );
}

// A generic enum's payload (`Option<T>`) determines `T` from the value — `Some(5)`
// and `Some(true)` must both compile (the generic payload position is skipped by
// the `type_mentions_generic` screen, so no false positive).
#[test]
fn generic_enum_payload_infers_and_compiles() {
    let src = wrap(
        "",
        "    let o: Option<i64> = Some(5);\n\
         \x20   let b: Option<bool> = Some(true);\n\
         \x20   return 0;",
    );
    assert!(
        compile_tool(&src).is_ok(),
        "`Some(5)` / `Some(true)` (generic payloads) must compile, got {:?}",
        codes_of(&src)
    );
}

fn assert_unit_variant_twins_are_byte_equal(label: &str, qualified: &str, bare: &str) {
    let qualified = compile_tool(qualified)
        .unwrap_or_else(|e| panic!("{label}: qualified control must compile: {e:?}"));
    let bare =
        compile_tool(bare).unwrap_or_else(|e| panic!("{label}: bare variant must compile: {e:?}"));
    assert_eq!(
        bare.wasm, qualified.wasm,
        "{label}: bare and qualified unit variants must register the same concrete enum layout"
    );
}

#[test]
fn generic_unit_variant_layout_is_context_independent() {
    let declaration = "enum E<T> { V(T, i64), N }";
    let qualified_let = wrap(declaration, "    let e: E<i64> = E::N;\n    return 0;");
    let bare_let = wrap(declaration, "    let e: E<i64> = N;\n    return 0;");
    assert_unit_variant_twins_are_byte_equal("annotated let", &qualified_let, &bare_let);

    let qualified_return = wrap(
        &format!("{declaration}\nfn make() -> E<i64> {{ return E::N; }}"),
        "    let e: E<i64> = make();\n    return 0;",
    );
    let bare_return = wrap(
        &format!("{declaration}\nfn make() -> E<i64> {{ return N; }}"),
        "    let e: E<i64> = make();\n    return 0;",
    );
    assert_unit_variant_twins_are_byte_equal("return", &qualified_return, &bare_return);

    let qualified_arg = wrap(
        &format!("{declaration}\nfn take(e: E<i64>) -> i64 {{ return 0; }}"),
        "    return take(E::N);",
    );
    let bare_arg = wrap(
        &format!("{declaration}\nfn take(e: E<i64>) -> i64 {{ return 0; }}"),
        "    return take(N);",
    );
    assert_unit_variant_twins_are_byte_equal("call argument", &qualified_arg, &bare_arg);

    let multi_declaration = "enum Either<A, B> { L(A), R(B), N }";
    let qualified_multi = wrap(
        multi_declaration,
        "    let e: Either<i64, str> = Either::N;\n    return 0;",
    );
    let bare_multi = wrap(
        multi_declaration,
        "    let e: Either<i64, str> = N;\n    return 0;",
    );
    assert_unit_variant_twins_are_byte_equal(
        "multi-parameter annotated let",
        &qualified_multi,
        &bare_multi,
    );
}

// ── Record construction: the literal must name a declared record (IR-01 class b) ──
//
// `R { a: 1 }` where `R` names no `record` was accepted by the type checker and
// typed `Named("R")`, so the literal reached AIR lowering, which found no layout
// for it and panicked (`air.rs`, "non-synthetic record missing from the field
// registry"). Every such literal is now refused where it is written: T066 when no
// type has that name, T121 when the name is a declared type that is not a record.
// Asserted as exact code multisets: a panic, an accept or a cascade all fail.

/// The exact diagnostic-code multiset of a source, sorted (order-insensitive,
/// multiplicity-exact).
fn sorted_codes(codes: Vec<String>) -> Vec<String> {
    let mut codes = codes;
    codes.sort();
    codes
}

fn tool_codes(src: &str) -> Vec<String> {
    sorted_codes(codes_of(src))
}

fn module_codes(src: &str) -> Vec<String> {
    sorted_codes(sigil_test_utils::pipeline::compile_module_codes(src))
}

// The audit's class-b input, verbatim: an undeclared name.
#[test]
fn record_literal_of_an_undeclared_name_is_t066() {
    let src = "module m;\nfn f(x: i64) -> i64 {\nlet y = R { a: 1 };\nreturn 0;\n}\n";
    assert_eq!(
        module_codes(src),
        ["T066"],
        "`R {{ a: 1 }}` with no `R` declared"
    );
}

// A misspelled record name in a tool: one T066, and the field reads that follow
// it do not cascade.
#[test]
fn record_literal_of_a_misspelled_record_is_t066() {
    let src = wrap(
        "record Pair { a: i64, b: i64 }",
        "    let p = Pairs { a: 1, b: 2 };\n    return p.a + p.b;",
    );
    assert_eq!(tool_codes(&src), ["T066"], "`Pairs` is not declared");
}

// Under an annotation naming a declared record, the refused literal takes that
// record's type, so the annotation is not also reported (T046, "annotation not
// supported"), and the read that follows types.
#[test]
fn record_literal_of_a_misspelled_record_under_annotation_is_only_t066() {
    let src = wrap(
        "record Pair { a: i64, b: i64 }",
        "    let p: Pair = Pairs { a: 1, b: 2 };\n    return p.a;",
    );
    assert_eq!(tool_codes(&src), ["T066"], "`Pairs` is not declared");
}

// An enum's name is a type, not a record (`E::A` builds its values).
#[test]
fn record_literal_of_an_enum_is_t121() {
    let src = wrap("enum E { A, B }", "    let e = E { a: 1 };\n    return 0;");
    assert_eq!(tool_codes(&src), ["T121"], "`E` is an enum");
}

// A capability type cannot be built from a literal: it would forge authority.
// This literal used to panic in AIR before the capability gate (C001) saw it.
#[test]
fn record_literal_of_a_cap_type_is_t121() {
    let src = wrap(
        "cap type Fuel { burn }",
        "    let c = Fuel { burn: 1 };\n    return 0;",
    );
    assert_eq!(tool_codes(&src), ["T121"], "`Fuel` is a capability type");
}

#[test]
fn record_literal_of_an_actor_is_t121() {
    let src = "module m;\nactor Counter {\n    state { n: i64 }\n    init() { n = 0; }\n    on Get() -> i64 { return n; }\n}\nfn f() -> i64 {\n    let c = Counter { n: 1 };\n    return 0;\n}\n";
    assert_eq!(module_codes(src), ["T121"], "`Counter` is an actor");
}

// A type alias names a record's type in annotations, but a literal builds the
// record by its declared name; the alias spelling is refused, not lowered. The
// field reads after it do not cascade (before, each read was a T121 of its own).
#[test]
fn record_literal_through_a_type_alias_is_t121() {
    let src = wrap(
        "record Pair { a: i64, b: i64 }\ntype P = Pair;",
        "    let p = P { a: 1, b: 2 };\n    return p.a + p.b;",
    );
    assert_eq!(tool_codes(&src), ["T121"], "`P` is an alias, not a record");
}

// A module-qualified spelling is not a record name either.
#[test]
fn record_literal_with_a_qualified_name_is_t066() {
    let src = wrap(
        "record Pair { a: i64, b: i64 }",
        "    let p = tool::Pair { a: 1, b: 2 };\n    return 0;",
    );
    assert_eq!(
        tool_codes(&src),
        ["T066"],
        "`tool::Pair` is not a declared name"
    );
}

// ── Record construction: the field SET (IR-04, IR-01 class c) ────────────────────
//
// A record literal must give each field its `record` declares exactly once. The
// checker never compared the two sets, while AIR lays a literal out from the
// fields it WRITES and every `r.f` reads at the declared offset: a missing field
// under-allocated the record, so `c.z` read (or wrote) the next heap object; a
// repeated field took the slot of the field after it; an unknown field landed at
// offset 0 or, beside a second field, panicked in AIR's declaration-order sort.
// Now a missing or repeated field is T284 and an unknown field T120, at the
// literal, and the refused literal cascades nothing.

// The audit's adjacent READ: `c.z` returned `D`'s `secret` (1123456).
#[test]
fn record_literal_missing_field_read_is_t284() {
    let src = wrap(
        "record C { x: i64, z: i64 }\nrecord D { secret: i64 }",
        "    let c = C { x: 7 };\n    let d = D { secret: 123456 };\n    return 0 - (c.z + 1000000);",
    );
    assert_eq!(tool_codes(&src), ["T284"], "`C {{ x: 7 }}` omits `z`");
}

// The audit's adjacent WRITE: `c.z = 777` changed `d.v` (1000777).
#[test]
fn record_literal_missing_field_write_is_t284() {
    let src = wrap(
        "record C { x: i64, z: i64 }\nrecord D { v: i64 }",
        "    let mut c = C { x: 7 };\n    let d = D { v: 5 };\n    c.z = 777;\n    return 0 - (d.v + 1000000);",
    );
    assert_eq!(tool_codes(&src), ["T284"], "`C {{ x: 7 }}` omits `z`");
}

// Annotated binding, missing field read (`rec_missing_field_used`).
#[test]
fn record_literal_missing_field_under_annotation_is_t284() {
    let src = wrap(
        "record Pair { a: i64, b: i64 }",
        "    let p: Pair = Pair { a: 7 };\n    return 0 - (p.b + 1000);",
    );
    assert_eq!(tool_codes(&src), ["T284"], "`Pair {{ a: 7 }}` omits `b`");
}

// A repeated field (`rec_dup`): the second `a` was laid out in `b`'s slot.
#[test]
fn record_literal_repeated_field_is_t284() {
    let src = wrap(
        "record Pair { a: i64, b: i64 }",
        "    let p: Pair = Pair { a: 7, a: 8 };\n    return 0 - (p.a * 100 + p.b + 100000);",
    );
    assert_eq!(
        tool_codes(&src),
        ["T284", "T284"],
        "`a` is given twice and `b` is omitted: one T284 each"
    );
}

// A repeated field with every declared field also given: still refused.
#[test]
fn record_literal_repeated_field_with_all_fields_is_t284() {
    let src = wrap(
        "record Pair { a: i64, b: i64 }",
        "    let p = Pair { a: 7, b: 9, a: 8 };\n    return p.a;",
    );
    assert_eq!(tool_codes(&src), ["T284"], "`a` is given twice");
}

// A single unknown field (`rec_wrong_field_used`): `p.x` read `y`'s value.
#[test]
fn record_literal_single_unknown_field_is_t120_and_t284() {
    let src = wrap(
        "record Point { x: i64 }",
        "    let p: Point = Point { y: 7 };\n    return 0 - (p.x + 1000);",
    );
    assert_eq!(
        tool_codes(&src),
        ["T120", "T284"],
        "`y` is not a field of `Point`, and `x` is omitted"
    );
}

// The same, unannotated and never read (`rec_wrong_field_unannotated`).
#[test]
fn record_literal_single_unknown_field_unannotated_is_t120_and_t284() {
    let src = wrap(
        "record Point { x: i64 }",
        "    let p = Point { y: 7 };\n    return 0 - 1;",
    );
    assert_eq!(
        tool_codes(&src),
        ["T120", "T284"],
        "`y` unknown, `x` omitted"
    );
}

// An extra unknown field beside the declared ones (`rec_extra`): panicked in AIR.
#[test]
fn record_literal_extra_unknown_field_is_t120() {
    let src = wrap(
        "record Pair { a: i64, b: i64 }",
        "    let p: Pair = Pair { a: 7, b: 9, zz: 5 };\n    return 0 - (p.a * 100 + p.b + 100000);",
    );
    assert_eq!(tool_codes(&src), ["T120"], "`zz` is not a field of `Pair`");
}

// A renamed field (`rec_renamed`): panicked in AIR.
#[test]
fn record_literal_renamed_field_is_t120_and_t284() {
    let src = wrap(
        "record Pair { a: i64, b: i64 }",
        "    let p: Pair = Pair { a: 7, zz: 9 };\n    return 0 - (p.a * 100 + p.b + 100000);",
    );
    assert_eq!(
        tool_codes(&src),
        ["T120", "T284"],
        "`zz` unknown, `b` omitted"
    );
}

// The audit's class-c input, verbatim (a module, no tool entry).
#[test]
fn record_literal_unknown_field_class_c_input_is_t120_and_t284() {
    let src = "module m;\nrecord C { x: i64, z: i64 }\nfn f() -> i64 {\n    let c = C { q: 55, x: 7 };\n    return 0;\n}\n";
    assert_eq!(
        module_codes(src),
        ["T120", "T284"],
        "`q` unknown, `z` omitted"
    );
}

// A generic record is held to its declared field set too.
#[test]
fn generic_record_literal_missing_field_is_t284() {
    let src = wrap(
        "record Two<T> { a: T, b: T }",
        "    let h = Two { a: 42 };\n    return h.b;",
    );
    assert_eq!(tool_codes(&src), ["T284"], "`Two {{ a: 42 }}` omits `b`");
}

// A nested literal is checked where it is written.
#[test]
fn nested_record_literal_missing_field_is_t284() {
    let src = wrap(
        "record In { x: i64, y: i64 }\nrecord Out { inner: In, n: i64 }",
        "    let o = Out { inner: In { x: 1 }, n: 2 };\n    return o.inner.y;",
    );
    assert_eq!(
        tool_codes(&src),
        ["T284"],
        "the inner `In {{ x: 1 }}` omits `y`"
    );
}

// Widening: a literal omitting a REFINED field was accepted, so the field's `where`
// clause was never checked and `p.v` read past the record.
#[test]
fn refined_record_literal_missing_the_refined_field_is_t284() {
    let src = wrap(
        "record Pos { v: i64, w: i64 } where v > 0",
        "    let p = Pos { w: 5 };\n    return p.v;",
    );
    assert_eq!(tool_codes(&src), ["T284"], "`Pos {{ w: 5 }}` omits `v`");
}

// Widening: a partial literal stored in actor state was accepted.
#[test]
fn actor_state_init_partial_literal_is_t284() {
    let src = "module m;\nrecord P { a: i64, b: i64 }\nactor A {\n    state { p: P }\n    init() { p = P { a: 1 }; }\n    on Get() -> i64 { return p.b; }\n}\n";
    assert_eq!(module_codes(src), ["T284"], "`P {{ a: 1 }}` omits `b`");
}

// ── Record construction: the field-set controls (unchanged verdicts) ────────────

// `rec_ok` and `rec_swapped`: every field once, in either order, compiles.
#[test]
fn record_literal_with_every_field_once_compiles_in_any_order() {
    for body in [
        "    let p: Pair = Pair { a: 7, b: 9 };\n    return 0 - (p.a * 100 + p.b + 100000);",
        "    let p: Pair = Pair { b: 9, a: 7 };\n    return 0 - (p.a * 100 + p.b + 100000);",
    ] {
        let src = wrap("record Pair { a: i64, b: i64 }", body);
        assert_eq!(tool_codes(&src), Vec::<String>::new(), "{body}");
    }
}

// `rec_wrongtype`: a wrong-typed value of a declared field stays exactly T071.
#[test]
fn record_literal_wrong_typed_field_stays_t071() {
    let src = wrap(
        "record Pair { a: i64, b: i64 }",
        "    let p: Pair = Pair { a: true, b: 9 };\n    return 0 - (p.a * 100 + p.b + 100000);",
    );
    assert_eq!(tool_codes(&src), ["T071"], "`a: true` into an i64 field");
}

// ── `==` / `!=` on aggregates (SD-1, owner decision b of 2026-11-10) ────────────
//
// `==` compared two aggregates' ADDRESSES, so `P { x: 1 } == P { x: 1 }` was false
// and `Some(1) == Some(1)` too, with no diagnostic. Decision b: an enum whose every
// variant is fieldless compares by tag (the lowering half); every other aggregate —
// a record, a tuple, an array, `Option`/`Result`, an enum with a payload variant — is
// refused with T055 until structural equality exists. Scalars and `str` unchanged.
// The owner's follow-up of 2026-11-11 refuses a reference, a slice and a closure
// too, and keeps identity for the five handle types (raw pointers, `ActorRef`,
// capability values, `Region`, `Slot`; pinned at the classifier, in `resolve.rs`).

fn eq_module(decls: &str, sig: &str, body: &str) -> String {
    format!("module m;\n{decls}\nfn f({sig}) -> bool {{ {body} }}\n")
}

#[test]
fn record_equality_is_t055() {
    let src = eq_module(
        "record P { x: i64, y: i64 }",
        "a: P, b: P",
        "return a == b;",
    );
    assert_eq!(module_codes(&src), ["T055"], "`==` on a record");
    let src = eq_module(
        "record P { x: i64, y: i64 }",
        "a: P, b: P",
        "return a != b;",
    );
    assert_eq!(module_codes(&src), ["T055"], "`!=` on a record");
}

#[test]
fn payload_enum_equality_is_t055() {
    let src = eq_module(
        "enum S { Circle(i64), Unit }",
        "a: S, b: S",
        "return a == b;",
    );
    assert_eq!(
        module_codes(&src),
        ["T055"],
        "an enum with a payload variant"
    );
}

#[test]
fn option_and_result_equality_is_t055() {
    let src = eq_module("", "a: Option<i64>, b: Option<i64>", "return a == b;");
    assert_eq!(
        module_codes(&src),
        ["T055"],
        "`Option` has a payload variant"
    );
    let src = eq_module(
        "",
        "a: Result<i64, str>, b: Result<i64, str>",
        "return a != b;",
    );
    assert_eq!(
        module_codes(&src),
        ["T055"],
        "`Result` has payload variants"
    );
}

#[test]
fn tuple_and_array_equality_is_t055() {
    let src = eq_module("", "a: (i64, i64), b: (i64, i64)", "return a == b;");
    assert_eq!(module_codes(&src), ["T055"], "a tuple");
    let src = eq_module("", "a: [i64; 2], b: [i64; 2]", "return a == b;");
    assert_eq!(module_codes(&src), ["T055"], "an array");
}

// A stdlib collection is a record: `Vec` equality compared the two headers' addresses.
#[test]
fn vec_equality_is_t055() {
    let src = "module m;\nfn f() -> bool ! { Alloc } {\n    let a: Vec<i64> = Vec::new();\n    let b: Vec<i64> = Vec::new();\n    return a == b;\n}\n";
    assert_eq!(module_codes(src), ["T055"], "`Vec` is a record");
}

// A generic body is checked again at each instance, so `same::<P>` is refused there.
#[test]
fn generic_equality_instantiated_at_a_record_is_t055() {
    let src = "module m;\nrecord P { x: i64 }\nfn same<T>(a: T, b: T) -> bool { return a == b; }\nfn f() -> bool { let p = P { x: 1 }; let q = P { x: 1 }; return same(p, q); }\n";
    assert_eq!(
        module_codes(src),
        ["T055"],
        "`same` instantiated at a record"
    );
}

// The follow-up to decision b (owner, 2026-11-11): `==` on a reference compared where
// the two point, on a slice which view each is, on a closure which closure each is —
// never what they hold, the trap above. Refused with T055, `==` and `!=` alike.
#[test]
fn reference_equality_is_t055() {
    for (sig, body, label) in [
        ("a: &P, b: &P", "return a == b;", "`&P`"),
        ("a: &P, b: &P", "return a != b;", "`!=` on `&P`"),
        ("a: &mut P, b: &mut P", "return a == b;", "`&mut P`"),
        ("a: &i64, b: &i64", "return a == b;", "`&i64`"),
    ] {
        let src = eq_module("record P { x: i64 }", sig, body);
        assert_eq!(module_codes(&src), ["T055"], "{label}");
    }
}

#[test]
fn slice_equality_is_t055() {
    let src = eq_module("", "a: &[i64], b: &[i64]", "return a == b;");
    assert_eq!(module_codes(&src), ["T055"], "two slice parameters");
    let src = eq_module(
        "",
        "",
        "let a: [i64; 2] = [1, 2]; let s = &a[0..2]; let t = &a[0..2]; return s != t;",
    );
    assert_eq!(module_codes(&src), ["T055"], "two slice expressions");
}

#[test]
fn closure_equality_is_t055() {
    let src = eq_module("", "g: Fn(i64) -> i64, h: Fn(i64) -> i64", "return g == h;");
    assert_eq!(module_codes(&src), ["T055"], "two `Fn` parameters");
    let src = eq_module(
        "",
        "",
        "let g = fn(x: i64) -> i64 { return x; }; let h = g; return g == h;",
    );
    assert_eq!(module_codes(&src), ["T055"], "a closure and its copy");
}

// A generic body is checked only at its instances, so `same` is refused at `&P`.
#[test]
fn generic_equality_instantiated_at_a_reference_is_t055() {
    let src = "module m;\nrecord P { x: i64 }\nfn same<T>(a: T, b: T) -> bool { return a == b; }\nfn f(a: &P, b: &P) -> bool { return same(a, b); }\n";
    assert_eq!(
        module_codes(src),
        ["T055"],
        "`same` instantiated at a reference"
    );
}

// ── `==` / `!=` controls: verdicts SD-1 must not move ──────────────────────────

#[test]
fn fieldless_enum_equality_is_admitted() {
    let src = eq_module("enum C { Red, Green }", "a: C, b: C", "return a == b;");
    assert_eq!(
        module_codes(&src),
        Vec::<String>::new(),
        "fieldless: by tag"
    );
    let src = eq_module("enum C { Red, Green }", "a: C", "return a != C::Green;");
    assert_eq!(
        module_codes(&src),
        Vec::<String>::new(),
        "against a variant"
    );
}

// A fieldless enum compares only with a value of its own enum (equal tags of two enums name
// different variants), so the checker refuses any other pairing as incomparable operands.
#[test]
fn fieldless_enum_against_another_type_is_t055() {
    let src = eq_module(
        "enum C { R, G }\nenum D { X, Y }",
        "a: C, b: D",
        "return a == b;",
    );
    assert_eq!(module_codes(&src), ["T055"], "two fieldless enums");
    let src = eq_module("enum C { R, G }", "a: C, b: i64", "return a != b;");
    assert_eq!(
        module_codes(&src),
        ["T055"],
        "a fieldless enum and an integer"
    );
}

// A name that declares nothing is refused where it is written, so the comparison adds no
// code of its own; the lowering refuses such a comparison too (the lowering rows below).
#[test]
fn equality_on_a_name_that_declares_nothing_is_refused_at_the_name() {
    let src = eq_module("", "a: Nope, b: Nope", "return a == b;");
    assert_eq!(
        module_codes(&src),
        ["T066", "T066"],
        "an unknown type, at each parameter"
    );
}

#[test]
fn scalar_str_and_u256_equality_is_unchanged() {
    for (sig, label) in [
        ("a: i64, b: i64", "i64"),
        ("a: bool, b: bool", "bool"),
        ("a: str, b: str", "str"),
        ("a: u256, b: u256", "u256"),
    ] {
        let src = eq_module("", sig, "return a == b;");
        assert_eq!(module_codes(&src), Vec::<String>::new(), "{label}");
    }
}

// The wide-integer arm keeps its refusal for the shapes it owns: a bare `i256` keeps its wording,
// and an aggregate holding `u256` takes SD-1's message and hint for its class (C2 review 1).
#[test]
fn wide_integer_aggregate_equality_stays_t055() {
    let src = eq_module("", "a: i256, b: i256", "return a == b;");
    assert_eq!(module_codes(&src), ["T055"], "i256");
    let src = eq_module("record W { v: u256 }", "a: W, b: W", "return a == b;");
    assert_eq!(module_codes(&src), ["T055"], "a record holding u256");
}

// What the three new refusals' hints say to write instead compiles: the fields
// through the references, the length and then the elements of the slices (`len()`
// is a `u32`), and the closures' results.
#[test]
fn reference_slice_and_closure_hint_spellings_compile() {
    let src = eq_module(
        "record P { x: i64, y: i64 }",
        "a: &P, b: &P",
        "return a.x == b.x && a.y == b.y;",
    );
    assert_eq!(
        module_codes(&src),
        Vec::<String>::new(),
        "the fields through the references"
    );
    let src = "module m;\nfn f(a: &[i64], b: &[i64]) -> bool {\n    if a.len() != b.len() { return false; }\n    let mut i: u32 = 0;\n    while i < a.len() { if a[i] != b[i] { return false; } i = i + 1; }\n    return true;\n}\n";
    assert_eq!(
        module_codes(src),
        Vec::<String>::new(),
        "the length, then the elements"
    );
    let src = eq_module(
        "",
        "g: Fn(i64) -> i64, h: Fn(i64) -> i64",
        "return g(1) == h(1);",
    );
    assert_eq!(
        module_codes(&src),
        Vec::<String>::new(),
        "the closures' results"
    );
}

// ── `==` / `!=` in the lowering (SD-1, the lowering half) ───────────────────────
//
// The lowering classifies `==` / `!=` operands with the checker's own `equality_operand`:
// a fieldless enum compares tags (runtime rows in sigil-runtime's
// `match_dispatch_runtime.rs`), and an operand the checker refuses is refused again with
// its T055, never lowered to the address compare it used to get. The checker refuses
// every such source program first, so these rows retype the operands of a program it
// accepted and lower that typed program directly.

/// The diagnostic codes `air::lower_checked` reports for `src` (one `return a == b;` in
/// `f`) once that comparison's operands are retyped to `lhs` and `rhs`; empty when it
/// lowers.
fn lowering_codes_with_operands(src: &str, lhs: Type, rhs: Type) -> Vec<String> {
    let mut program = typecheck_or_panic(src);
    let mut retyped = 0;
    for function in program
        .modules
        .iter_mut()
        .flat_map(|m| m.functions.iter_mut())
    {
        for statement in &mut function.body.statements {
            if let TypedStmt::Return(ret) = statement
                && let Some(value) = &mut ret.value
                && let TypedExprKind::Binary(binary) = &mut value.kind
            {
                binary.lhs.ty = lhs.clone();
                binary.rhs.ty = rhs.clone();
                retyped += 1;
            }
        }
    }
    assert_eq!(retyped, 1, "one comparison to retype in:\n{src}");
    match air::lower_checked(&program) {
        Ok(_) => Vec::new(),
        Err(refusals) => sorted_codes(
            refusals
                .iter()
                .map(|d| d.code().as_str().to_owned())
                .collect(),
        ),
    }
}

#[test]
fn the_lowering_refuses_a_refused_operand_the_checker_let_through() {
    let src = "module m;\nrecord P { x: i64 }\nenum C { R, G }\nenum D { X, Y }\n\
               fn f(a: i64, b: i64) -> bool { return a == b; }\n";
    let record = || Type::Named("P".into(), vec![]);
    let fieldless = |name: &str| Type::Named(name.into(), vec![]);
    assert_eq!(
        lowering_codes_with_operands(src, record(), record()),
        ["T055"],
        "a record"
    );
    assert_eq!(
        lowering_codes_with_operands(
            src,
            Type::Tuple(vec![Type::I64, Type::I64]),
            Type::Tuple(vec![Type::I64, Type::I64]),
        ),
        ["T055"],
        "a tuple"
    );
    assert_eq!(
        lowering_codes_with_operands(src, fieldless("C"), Type::I64),
        ["T055"],
        "a fieldless enum against an integer"
    );
    // Round 1 of C2's review: the tag compare matched any two fieldless enums, so `C` against
    // `D` compared `R`'s tag with `X`'s and answered true; and a name that declares nothing
    // fell through to the address compare. Each lowered with no refusal before this row.
    assert_eq!(
        lowering_codes_with_operands(src, fieldless("C"), fieldless("D")),
        ["T055"],
        "two different fieldless enums"
    );
    assert_eq!(
        lowering_codes_with_operands(src, fieldless("Nope"), fieldless("Nope")),
        ["T055"],
        "a name that declares nothing"
    );
    // The retyping alone refuses nothing: the same program at `bool` lowers, and so does
    // one fieldless enum against itself (by tag).
    assert_eq!(
        lowering_codes_with_operands(src, Type::Bool, Type::Bool),
        Vec::<String>::new(),
        "control: a scalar"
    );
    assert_eq!(
        lowering_codes_with_operands(src, fieldless("C"), fieldless("C")),
        Vec::<String>::new(),
        "control: one fieldless enum"
    );
}
