//! Construct parts typed by the slot they are written to — RUNTIME value-correctness (SR-032).
//!
//! WHY THIS TEST EXISTS. A construct lays each part out at the width of the part's OWN type:
//! `lower_enum_construct` advances its payload offset by `lower_type(arg.ty).width()`, a tuple
//! goes through `flatten_record`, which does the same per element, and an array literal strides
//! by its `elem_type`. Every reader uses the width of the slot's DECLARED type instead: a `match`
//! arm reads a payload at the offsets of the variant's declared types, `let (a, b) = t` reads at
//! the offsets of the tuple type it holds, and `a[i]` steps by the declared element width. The
//! two agree only when the type checker types each part by its slot. Enum constructor arguments,
//! tuple elements, array elements and assigned values were inferred with no expected type, so an
//! integer literal there took its `i64` default (PIL N17) and a generic construct took the `i64`
//! instance. `E::V(3, 40)` for `V(i32, i64)` stored `3` as 8 bytes, and the `match` read `b` as
//! `40 << 32`. Nothing failed: the module validated and returned a plausible wrong number, which
//! is why only a value assertion catches it. A literal that did not fit its slot was not rejected
//! either: `S::V(5000000000)` for `V(i32)` compiled and stored 8 bytes into a 4-byte slot.
//!
//! WHAT IS COMPARED. Each program reads the slots back through the reader the defect broke and
//! returns `0 - value`; the harness decodes the negative sentinel, and each test asserts the
//! exact value. Each comment gives the value the compiler before the fix returned, measured on
//! the same program. The rejects are exact code sets (STYLE §4.7), each beside an accept twin
//! one edit away (§4.6), so a checker that stopped emitting the code fails too. One test reads
//! the instances the type checker registers instead: the cell size it pins is not observable
//! through a reader, since a `match` reads only the variant the tag names.
//!
//! KNOWN GAPS. The `known_gap_*` tests pin, at their measured values, the one shape of this class
//! that the fix leaves open and the defects found while testing it. Each is written to FAIL when
//! its gap closes, so the closing change updates `tests/attack/KNOWN_GAPS.md` with it.

use sigil_compiler::CompileOptions;
use sigil_compiler::air::mangle_type;
use sigil_compiler::compile_tool;
use sigil_compiler::source::SourceFile;
use sigil_compiler::type_check::Type;
use sigil_compiler::{name_resolution, parser, type_check};
use sigil_runtime::ephemeral::ToolError;
use sigil_runtime::execute_ephemeral;
use sigil_runtime::grants::IoGrants;
use sigil_test_utils::snapshot::wat_of;

/// Compile + run a full module whose `tool_main` returns `0 - K`: K, or how the run ended
/// otherwise (it did not compile, the engine refused the module, it trapped without the sentinel).
fn run(src: &str) -> Result<i64, String> {
    let result = compile_tool(src).map_err(|e| {
        let codes: Vec<&str> = e.diagnostics().iter().map(|d| d.code().as_str()).collect();
        format!("it does not compile: {codes:?}")
    })?;
    match execute_ephemeral(
        &result.wasm,
        b"",
        result.fuel_budget.max(1_000_000_000),
        &IoGrants::none(),
    ) {
        Err(ToolError::Trapped { message }) => {
            let prefix = "tool returned error (";
            let Some(found) = message.find(prefix) else {
                return Err(format!(
                    "a genuine trap, not the negative sentinel: {message}"
                ));
            };
            let start = found + prefix.len();
            let Some(end) = message[start..].find(')') else {
                return Err(format!("a malformed trap: {message}"));
            };
            message[start..start + end]
                .parse::<i64>()
                .map_err(|e| format!("no trap code in {message:?}: {e}"))
        }
        other => Err(format!("not the negative sentinel: {other:?}")),
    }
}

/// Compile + run a full module whose `tool_main` returns `0 - K`; decode K.
fn neg(src: &str) -> i64 {
    run(src).unwrap_or_else(|e| panic!("expected the negative sentinel: {e}"))
}

/// Diagnostic codes from compiling a module, in emission order (empty = clean).
fn codes_of(src: &str) -> Vec<String> {
    match compile_tool(src) {
        Ok(_) => Vec::new(),
        Err(e) => e
            .diagnostics()
            .iter()
            .map(|d| d.code().as_str().to_string())
            .collect(),
    }
}

/// A program's answer, for a test that reports every wrong row instead of stopping at the
/// first: its value when it compiles and returns the sentinel, else its diagnostic codes, else
/// one line saying how its run ended (`run`), so a module the engine refuses fails the test's own
/// comparison instead of panicking it.
fn answer(src: &str) -> Result<i64, Vec<String>> {
    let codes = codes_of(src);
    if codes.is_empty() {
        run(src).map_err(|e| vec![format!("not run: {e}")])
    } else {
        Err(codes)
    }
}

// ── enum payloads ───────────────────────────────────────────────────────────

/// The reported reproduction, verbatim. Before the fix: 171798691840 (`40 << 32`).
#[test]
fn payload_after_a_narrow_literal_payload_reads_back_exactly() {
    let src = "module tool;
enum E { V(i32, i64), N }
fn get(e: E) -> i64 {
    match e {
        E::V(a, b) => { return b; },
        E::N => { return 0; },
    }
    return 0;
}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let e: E = E::V(3, 40);
    return 0 - get(e);
}
";
    assert_eq!(neg(src), 40, "`b` must read 40, not the high half of `3`");
}

/// Literal-only arithmetic is a literal too. Before the fix: 171798692140.
#[test]
fn payload_after_narrow_literal_arithmetic_reads_back_exactly() {
    let src = "module tool;
enum E { V(i32, i64), N }
fn get(e: E) -> i64 {
    match e {
        E::V(a, b) => { return a.as_i64() * 100 + b; },
        E::N => { return 0; },
    }
    return 0;
}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let e: E = E::V(1 + 2, 40);
    return 0 - get(e);
}
";
    assert_eq!(neg(src), 340);
}

/// Every payload of a variant with two narrow slots, read back. Before the fix: 708 (`b` read the
/// high half of the stored `7`, and `c` read the stored `8`).
#[test]
fn every_payload_of_a_variant_with_two_narrow_slots_reads_back_exactly() {
    let src = "module tool;
enum E { V(i32, i32, i64), N }
fn get(e: E) -> i64 {
    match e {
        E::V(a, b, c) => { return a.as_i64() * 100 + b.as_i64() * 10 + c; },
        E::N => { return 0; },
    }
    return 0;
}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    return 0 - get(E::V(7, 8, 9));
}
";
    assert_eq!(neg(src), 789);
}

/// A bare variant constructor goes through the same slot pin as a qualified one (N14-PRB).
/// Before the fix: 171798691840.
#[test]
fn bare_variant_constructor_pins_its_payload_slots() {
    let src = "module tool;
enum E { Vv(i32, i64), Nn }
fn get(e: E) -> i64 {
    match e {
        E::Vv(a, b) => { return b; },
        E::Nn => { return 0; },
    }
    return 0;
}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    return 0 - get(Vv(3, 40));
}
";
    assert_eq!(neg(src), 40);
}

/// A `u256` payload is a pointer to a 32-byte cell; an unpinned literal was stored as an 8-byte
/// scalar in its place. Before the fix: 21474836480 (`5 << 32`).
#[test]
fn u256_payload_literal_leaves_later_payloads_intact() {
    let src = "module tool;
enum W { V(u256, i64), N }
fn get(e: W) -> i64 {
    match e {
        W::V(a, b) => { return b; },
        W::N => { return 0; },
    }
    return 0;
}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    return 0 - get(W::V(9, 5));
}
";
    assert_eq!(neg(src), 5);
}

/// An array literal payload is laid out at the declared element stride. Before the fix: 403
/// (`a[1]` read the high half of `4`).
#[test]
fn array_literal_payload_is_laid_out_at_the_declared_stride() {
    let src = "module tool;
enum A { V([i32; 2], i64), N }
fn get(e: A) -> i64 {
    match e {
        A::V(a, b) => {
            let x: i32 = a[0];
            let y: i32 = a[1];
            return x.as_i64() * 100 + y.as_i64() * 10 + b;
        },
        A::N => { return 0; },
    }
    return 0;
}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    return 0 - get(A::V([4, 5], 3));
}
";
    assert_eq!(neg(src), 453);
}

/// A tuple literal payload takes the declared element types. Before the fix: 171798691840.
#[test]
fn tuple_literal_payload_takes_the_declared_element_types() {
    let src = "module tool;
enum E { V((i32, i64)), N }
fn get(e: E) -> i64 {
    match e {
        E::V(t) => { let (a, b) = t; return b; },
        E::N => { return 0; },
    }
    return 0;
}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    return 0 - get(E::V((1, 40)));
}
";
    assert_eq!(neg(src), 40);
}

// ── generic instances: the construct is the instance its slot names ─────────

/// Before the fix the construct was `G<i64>` while the binding was `G<i32>`: 171798691840.
#[test]
fn generic_enum_under_a_let_annotation_builds_the_annotated_instance() {
    let src = "module tool;
enum G<T> { V(T, i64), N }
fn get(e: G<i32>) -> i64 {
    match e {
        G::V(a, b) => { return b; },
        G::N => { return 0; },
    }
    return 0;
}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let e: G<i32> = G::V(3, 40);
    return 0 - get(e);
}
";
    assert_eq!(neg(src), 40);
}

/// Before the fix: 171798691840.
#[test]
fn generic_enum_in_return_position_builds_the_declared_instance() {
    let src = "module tool;
enum G<T> { V(T, i64), N }
fn mk() -> G<i32> { return G::V(3, 40); }
fn get(e: G<i32>) -> i64 {
    match e {
        G::V(a, b) => { return b; },
        G::N => { return 0; },
    }
    return 0;
}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    return 0 - get(mk());
}
";
    assert_eq!(neg(src), 40);
}

/// Before the fix: 171798691840.
#[test]
fn generic_enum_as_an_argument_builds_the_parameter_instance() {
    let src = "module tool;
enum G<T> { V(T, i64), N }
fn get(e: G<i32>) -> i64 {
    match e {
        G::V(a, b) => { return b; },
        G::N => { return 0; },
    }
    return 0;
}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    return 0 - get(G::V(3, 40));
}
";
    assert_eq!(neg(src), 40);
}

/// A generic constructor nested in a payload builds the payload's instance. Before the fix:
/// 171798691840.
#[test]
fn generic_enum_nested_in_a_payload_builds_the_payload_instance() {
    let src = "module tool;
enum P<X> { Two(X, i64) }
enum E { V(P<i32>), N }
fn inner(p: P<i32>) -> i64 {
    match p {
        P::Two(a, b) => { return b; },
    }
    return 0;
}
fn get(e: E) -> i64 {
    match e {
        E::V(p) => { return inner(p); },
        E::N => { return 0; },
    }
    return 0;
}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    return 0 - get(E::V(P::Two(3, 40)));
}
";
    assert_eq!(neg(src), 40);
}

/// With no instance in view, a generic enum's concretely declared slot is still pinned; the
/// type parameter is inferred from its argument. Before the fix: 171798691840.
#[test]
fn concrete_slot_of_an_unannotated_generic_enum_is_pinned() {
    let src = "module tool;
enum B<T> { V(T, i32, i64), N }
fn get(e: B<bool>) -> i64 {
    match e {
        B::V(a, c, b) => { return b; },
        B::N => { return 0; },
    }
    return 0;
}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    return 0 - get(B::V(true, 7, 40));
}
";
    assert_eq!(neg(src), 40);
}

/// The place is the slot of an assignment. Before the fix: 171798691840.
#[test]
fn generic_enum_assigned_to_a_place_builds_the_place_instance() {
    let src = "module tool;
enum G<T> { V(T, i64), N }
fn get(e: G<i32>) -> i64 {
    match e {
        G::V(a, b) => { return b; },
        G::N => { return 0; },
    }
    return 0;
}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let mut g: G<i32> = G::N;
    g = G::V(3, 40);
    return 0 - get(g);
}
";
    assert_eq!(neg(src), 40);
}

/// A bare unit variant takes the instance of the slot it is written to (GAP 2 now sees the
/// payload slot). Before the fix this was rejected: the unit variant typed as the argless `M`.
#[test]
fn bare_unit_variant_payload_takes_the_slot_instance() {
    let src = "module tool;
enum M<T> { Jj(T), Nn }
enum E { V(M<i64>, i64), N }
fn get(e: E) -> i64 {
    match e {
        E::V(m, b) => { return b; },
        E::N => { return 0; },
    }
    return 0;
}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    return 0 - get(E::V(Nn, 40));
}
";
    assert_eq!(neg(src), 40);
}

/// The instances of the generic enum `name` that type-checking `src` registers, by mangled name.
fn registered_instances(src: &str, name: &str) -> Vec<String> {
    let source = SourceFile::new("<construct-slot-width>", src);
    let (ast, parse_diagnostics) = parser::parse(&source);
    assert!(parse_diagnostics.is_empty(), "the program must parse");
    let resolved = name_resolution::resolve(&ast).expect("the program must resolve");
    let (typed, _) = type_check::check_with_options(&resolved, &CompileOptions::default())
        .unwrap_or_else(|_| panic!("the program must type-check"));
    typed
        .enums
        .keys()
        .filter(|key| key.starts_with(name) && key.as_str() != name)
        .cloned()
        .collect()
}

/// A type parameter that no payload binds takes the expected instance's argument, as a unit
/// variant's parameters do. It used to become `Type::Error`, which lowers to zero width. Before
/// the fix this registered `Either__i64$error` (the literal at its `i64` default, `B` unbound);
/// with the payload typed but `B` still unbound it registered `Either__i32$error`, an 8-byte cell
/// where the instance its readers use, `Either<i32, i64>`, is 12 bytes.
#[test]
fn unbound_type_parameter_takes_the_expected_instance() {
    let src = "module tool;
enum Either<A, B> { L(A), R(B), N }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let e: Either<i32, i64> = Either::L(7);
    return input_len;
}
";
    let instance = mangle_type(&Type::Named("Either".into(), vec![Type::I32, Type::I64]));
    assert_eq!(registered_instances(src, "Either"), vec![instance]);
}

// ── tuple elements ──────────────────────────────────────────────────────────

/// The reported tuple-array shape. Before the fix: 103 (`a[1]` read the high half of `1`).
#[test]
fn narrow_array_in_a_tuple_reads_back_exactly() {
    let src = "module tool;
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let t: ([i32; 2], i64) = ([1, 2], 3);
    let (a, b) = t;
    let x: i32 = a[0];
    let y: i32 = a[1];
    return 0 - (x.as_i64() * 100 + y.as_i64() * 10 + b);
}
";
    assert_eq!(neg(src), 123);
}

/// Before the fix: 171798691940.
#[test]
fn narrow_tuple_element_under_a_let_annotation_reads_back() {
    let src = "module tool;
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let t: (i32, i64) = (1, 40);
    let (a, b) = t;
    return 0 - (a.as_i64() * 100 + b);
}
";
    assert_eq!(neg(src), 140);
}

/// Before the fix: 171798691940.
#[test]
fn narrow_tuple_element_in_return_position_reads_back() {
    let src = "module tool;
fn mk() -> (i32, i64) { return (1, 40); }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let (a, b) = mk();
    return 0 - (a.as_i64() * 100 + b);
}
";
    assert_eq!(neg(src), 140);
}

/// Before the fix: 171798691940.
#[test]
fn narrow_tuple_element_as_an_argument_reads_back() {
    let src = "module tool;
fn get(p: (i32, i64)) -> i64 { let (a, b) = p; return a.as_i64() * 100 + b; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    return 0 - get((1, 40));
}
";
    assert_eq!(neg(src), 140);
}

/// Before the fix: 171798691940.
#[test]
fn narrow_tuple_element_in_a_record_field_reads_back() {
    let src = "module tool;
record R { t: (i32, i64) }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let r: R = R { t: (1, 40) };
    let (a, b) = r.t;
    return 0 - (a.as_i64() * 100 + b);
}
";
    assert_eq!(neg(src), 140);
}

/// Before the fix: 171798691940.
#[test]
fn narrow_tuple_assigned_to_a_place_reads_back() {
    let src = "module tool;
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let mut t: (i32, i64) = (0, 0);
    t = (1, 40);
    let (a, b) = t;
    return 0 - (a.as_i64() * 100 + b);
}
";
    assert_eq!(neg(src), 140);
}

// ── array elements ──────────────────────────────────────────────────────────

/// Before the fix: 85899346120.
#[test]
fn array_of_narrow_tuples_reads_back() {
    let src = "module tool;
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let arr: [(i32, i64); 2] = [(1, 10), (2, 20)];
    let (a, b) = arr[1];
    return 0 - (a.as_i64() * 100 + b);
}
";
    assert_eq!(neg(src), 220);
}

/// Before the fix: 171798691840.
#[test]
fn array_of_generic_enums_builds_the_element_instance() {
    let src = "module tool;
enum G<T> { V(T, i64), N }
fn get(e: G<i32>) -> i64 {
    match e {
        G::V(a, b) => { return b; },
        G::N => { return 0; },
    }
    return 0;
}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let arr: [G<i32>; 1] = [G::V(3, 40)];
    return 0 - get(arr[0]);
}
";
    assert_eq!(neg(src), 40);
}

/// Before the fix this was rejected: the bare unit variant, element 0, typed as the argless `M`,
/// so element 1 failed the homogeneity check.
#[test]
fn bare_unit_variant_element_takes_the_element_instance() {
    let src = "module tool;
enum M<T> { Jj(T), Nn }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let a: [M<i64>; 2] = [Nn, Jj(7)];
    match a[1] {
        M::Jj(x) => { return 0 - x; },
        M::Nn => { return 0 - 1; },
    }
    return 0;
}
";
    assert_eq!(neg(src), 7);
}

// ── literals that do not fit a payload slot are rejected ────────────────────

/// Before the fix this compiled and stored 8 bytes into the 4-byte slot. The accept twin is the
/// largest `i32`.
#[test]
fn payload_literal_out_of_range_for_its_slot_is_rejected() {
    let module = |lit: &str| {
        format!(
            "module tool;
enum S {{ V(i32, i64), N }}
fn get(e: S) -> i64 {{
    match e {{
        S::V(a, b) => {{ return a.as_i64() + b; }},
        S::N => {{ return 0; }},
    }}
    return 0;
}}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {{
    return 0 - get(S::V({lit}, 1));
}}
"
        )
    };
    assert_eq!(codes_of(&module("2147483648")), vec!["T071"]);
    assert_eq!(neg(&module("2147483647")), 2147483648);
}

/// SIGIL does not convert an integer literal to `f64`; before the fix it compiled and stored the
/// literal's `i64` bits in the `f64` slot. The accept twin writes a float literal.
#[test]
fn integer_literal_for_a_float_payload_is_rejected() {
    let module = |lit: &str| {
        format!(
            "module tool;
enum F {{ V(f64), N }}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {{
    let f: F = F::V({lit});
    return 0 - 1;
}}
"
        )
    };
    assert_eq!(codes_of(&module("3")), vec!["T071"]);
    assert_eq!(neg(&module("3.0")), 1);
}

/// An overflowing literal leaf inside payload arithmetic is rejected like a top-level one: every
/// leaf must fit the slot (N20-PIL), so `0 - 2147483648` is rejected although its value would
/// fit. The accept twin's leaf is the largest `i32`.
#[test]
fn payload_arithmetic_with_an_out_of_range_leaf_is_rejected() {
    let module = |rhs: &str| {
        format!(
            "module tool;
enum S {{ V(i32), N }}
fn get(e: S) -> i64 {{
    match e {{
        S::V(a) => {{ return a.as_i64(); }},
        S::N => {{ return 0; }},
    }}
    return 0;
}}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {{
    return 0 - (get(S::V(0 - {rhs})) + 2147483648);
}}
"
        )
    };
    assert_eq!(codes_of(&module("2147483648")), vec!["T071"]);
    assert_eq!(neg(&module("2147483647")), 1);
}

// ── the slot type reaches arithmetic: an unsigned payload divides unsigned ──

/// `10 / 3` in a `u64` slot is a `u64` division. The value is the same either way for these
/// operands, so the evidence is the emitted opcode: before the fix the literals defaulted to
/// `i64` and the module divided with `i64.div_s`. The absence check is shown to detect a planted
/// signed division first (SC-P4): the same program over an `i64` payload must emit `i64.div_s`.
#[test]
fn unsigned_payload_arithmetic_divides_unsigned() {
    let signed = "module tool;
enum S { V(i64), N }
fn get(e: S) -> i64 {
    match e {
        S::V(a) => { return a; },
        S::N => { return 0; },
    }
    return 0;
}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let x: i64 = get(S::V(10 / 3));
    return 0 - 1;
}
";
    let planted = wat_of(&compile_tool(signed).expect("module should compile").wasm);
    assert!(
        planted.contains("i64.div_s"),
        "anti-stub: the detector must see the signed division an `i64` payload plants"
    );
    let src = "module tool;
enum U { V(u64), N }
fn get(e: U) -> u64 {
    match e {
        U::V(a) => { return a; },
        U::N => { return 0; },
    }
    return 0;
}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let x: u64 = get(U::V(10 / 3));
    return 0 - 1;
}
";
    let wat = wat_of(&compile_tool(src).expect("module should compile").wasm);
    assert!(
        wat.contains("i64.div_u"),
        "the payload's division must be unsigned"
    );
    assert!(
        !wat.contains("i64.div_s"),
        "no signed division may remain in the module"
    );
}

// ── a generic function's and a closure's arguments ──────────────────────────

/// A generic function's concrete parameter is a slot like a resolved function's. No argument of a
/// generic function was pinned, so the tuple was laid out as `(i64, i64)` and the instance read
/// `y` from the wrong bytes. Before the fix: 171798691940.
#[test]
fn generic_function_tuple_argument_takes_the_parameter_types() {
    let src = "module tool;
fn g<T>(a: T, t: (i32, i64)) -> i64 {
    let (x, y) = t;
    return x.as_i64() * 100 + y;
}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    return 0 - g(true, (1, 40));
}
";
    assert_eq!(neg(src), 140);
}

/// The generic-enum instance a generic function's parameter names. Before the fix: 171798692140.
#[test]
fn generic_function_enum_argument_builds_the_parameter_instance() {
    let src = "module tool;
enum G<T> { V(T, i64), N }
fn g<U>(a: U, e: G<i32>) -> i64 {
    match e {
        G::V(x, y) => { return x.as_i64() * 100 + y; },
        G::N => { return 0; },
    }
    return 0;
}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    return 0 - g(true, G::V(3, 40));
}
";
    assert_eq!(neg(src), 340);
}

/// An array literal written to a generic function's `[i32; 2]` parameter is laid out at a
/// 4-byte stride. Before the fix: 10.
#[test]
fn generic_function_array_argument_takes_the_parameter_stride() {
    let src = "module tool;
fn g<T>(a: T, arr: [i32; 2]) -> i64 {
    return arr[0].as_i64() * 10 + arr[1].as_i64();
}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    return 0 - g(true, [1, 2]);
}
";
    assert_eq!(neg(src), 12);
}

/// A parameter that mentions a type parameter is pinned once an earlier argument has bound it:
/// `a: T` binds `T = i64` before `t: (i32, T)` is inferred. Before the fix: 30064771472.
#[test]
fn generic_function_argument_after_its_binding_takes_the_instance_types() {
    let src = "module tool;
fn g<T>(a: T, t: (i32, T)) -> i64 {
    let (x, y) = t;
    return x.as_i64() * 100 + y;
}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let a: i64 = 0;
    return 0 - g(a, (4, 7));
}
";
    assert_eq!(neg(src), 407);
}

/// A type parameter that only a LATER argument binds: the tuple was inferred with no slot, and is
/// narrowed once the instance is known. Before the fix: 30064771472.
#[test]
fn generic_function_argument_bound_by_a_later_argument_is_narrowed() {
    let src = "module tool;
fn g<T>(t: (i32, T), a: T) -> i64 {
    let (x, y) = t;
    return x.as_i64() * 100 + y;
}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let a: i64 = 0;
    return 0 - g((4, 7), a);
}
";
    assert_eq!(neg(src), 407);
}

/// A type parameter that only a literal binds: the instance is `g<i64>`, as the literal defaults,
/// and the tuple is narrowed to its `(i32, i64)` parameter. Before the fix: 30064771472.
#[test]
fn generic_function_argument_bound_only_by_a_literal_is_narrowed() {
    let src = "module tool;
fn g<T>(a: T, t: (i32, T)) -> i64 {
    let (x, y) = t;
    return x.as_i64() * 100 + y;
}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    return 0 - g(0, (4, 7));
}
";
    assert_eq!(neg(src), 407);
}

/// A type parameter bound inside the argument itself: `y: i32` binds `T`, and the `5` beside it
/// takes `T` too. Before the fix: 17179869534.
#[test]
fn generic_function_argument_bound_inside_itself_is_narrowed() {
    let src = "module tool;
fn g<T>(t: (T, T, i64)) -> i64 {
    let (a, b, c) = t;
    return a.as_i64() * 100 + b.as_i64() * 10 + c;
}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let y: i32 = 3;
    return 0 - g((y, 5, 4));
}
";
    assert_eq!(neg(src), 354);
}

/// A turbofish names the instance before any argument is inferred, so every argument is pinned.
/// Before the fix: 171798691940.
#[test]
fn generic_function_turbofish_argument_takes_the_parameter_types() {
    let src = "module tool;
fn g<T>(a: T, t: (i32, i64)) -> i64 {
    let (x, y) = t;
    return x.as_i64() * 100 + y;
}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    return 0 - g::<bool>(true, (1, 40));
}
";
    assert_eq!(neg(src), 140);
}

/// A generic call had no argument check: an argument that does not fit its concrete parameter
/// compiled and the instance read it at the parameter's offsets. Each is now the resolved call's
/// T071; the twin that fits reads back. Before the fix the three compiled, returning 171798691940,
/// 4294967996 and 74798237697.
#[test]
fn generic_function_argument_that_does_not_fit_its_parameter_is_rejected() {
    let template = "module tool;
fn g<T>(a: T, t: (i32, i64)) -> i64 {
    let (x, y) = t;
    return x.as_i64() * 100 + y;
}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let t: TUPLE = (1, 40);
    let x: i64 = 7;
    return 0 - g(true, ARG);
}
";
    let src = |tuple: &str, arg: &str| template.replace("TUPLE", tuple).replace("ARG", arg);
    assert_eq!(codes_of(&src("(i64, i64)", "t")), vec!["T071"]);
    assert_eq!(codes_of(&src("(i32, i64)", "(x, 1)")), vec!["T071"]);
    assert_eq!(
        codes_of(&src("(i32, i64)", "(5000000000, 1)")),
        vec!["T071"]
    );
    assert_eq!(neg(&src("(i32, i64)", "t")), 140);
}

/// A closure-typed local's arguments are pinned to its parameter types, as a function's are.
/// Before the fix: 171798691940.
#[test]
fn closure_argument_takes_the_parameter_types() {
    let src = "module tool;
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let f = fn(t: (i32, i64)) -> i64 { let (x, y) = t; return x.as_i64() * 100 + y; };
    return 0 - f((1, 40));
}
";
    assert_eq!(neg(src), 140);
}

/// A bare unit variant typed without type arguments (no slot names its instance) fits the generic
/// enum parameter it is passed to: its cell holds only the tag. The argument check of the previous
/// change rejected it (T071, "expected `Option<i64>`, found `Option`"), though it returned 5.
#[test]
fn generic_function_argless_unit_variant_argument_fits_the_instance() {
    let src = "module tool;
fn or_default<T>(o: Option<T>, d: T) -> T {
    match o {
        Some(v) => { return v; },
        None => { return d; },
    }
    return d;
}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    return 0 - or_default(None, 5);
}
";
    assert_eq!(neg(src), 5);
}

/// A literal that does not fit its slot inside a compound argument narrowed after inference is
/// T071, as at a scalar slot. Before, the sum was narrowed to `i32` around an `i64` leaf (a module
/// the engine refused, or 100568041573 before the previous change), and an array literal's
/// element likewise; the twin that fits reads back.
#[test]
fn literal_out_of_range_inside_a_compound_argument_is_rejected() {
    let tuple = "module tool;
fn g<T>(t: (i32, T), a: T) -> i64 {
    let (x, y) = t;
    return x.as_i64() * 100 + y;
}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let a: i64 = 0;
    return 0 - g((1 + LEAF, 7), a);
}
";
    let array = "module tool;
fn f(arr: [i32; 1]) -> i64 { return arr[0].as_i64(); }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    return 0 - f([1 + 5000000000]);
}
";
    assert_eq!(codes_of(&tuple.replace("LEAF", "5000000000")), vec!["T071"]);
    assert_eq!(codes_of(array), vec!["T071"]);
    assert_eq!(neg(&tuple.replace("LEAF", "5")), 607);
}

/// A closure passed to a generic function's function-typed parameter was checked for its effect
/// row only. One taking an `i64` for `Fn(i32) -> T` compiled and trapped at the call; one taking a
/// `(i64, i64)` for `Fn((i32, i64)) -> T` ran, reading its pinned `(i32, i64)` argument at other
/// offsets (17179869184100; on main both sides used `i64` widths and it returned 140 by accident).
/// Each is now T071; the closure with the parameter's types reads back.
#[test]
fn generic_closure_argument_types_are_checked() {
    let scalar = "module tool;
fn apply<T>(f: Fn(i32) -> T, x: i32) -> T { return f(x); }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let c = fn(a: PARAM) -> i64 { return 0 + 1; };
    return 0 - apply(c, 5);
}
";
    let tuple = "module tool;
fn apply<T>(f: Fn((i32, i64)) -> T, t: (i32, i64)) -> T { return f(t); }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let c = fn(p: PARAM) -> i64 { let (a, b) = p; return a.as_i64() * 100 + b; };
    return 0 - apply(c, (1, 40));
}
";
    assert_eq!(codes_of(&scalar.replace("PARAM", "i64")), vec!["T071"]);
    assert_eq!(
        codes_of(
            &tuple
                .replace("PARAM", "(i64, i64)")
                .replace("a.as_i64()", "a")
        ),
        vec!["T071"]
    );
    assert_eq!(neg(&scalar.replace("PARAM", "i32")), 1);
    assert_eq!(neg(&tuple.replace("PARAM", "(i32, i64)")), 140);
}

/// The generic argument check reports only a value stored otherwise than the instance reads it. A
/// `u64` passed where a literal bound the parameter, so that the literal's `i64` instance reads it
/// (X-M7), is stored alike, and so is a bare `None` typed without arguments: at the top, inside a
/// tuple, bound to a local, or passed in to a closure that reads an `Option<i64>`. Main passed
/// each as it is and returned these values. The fourth review's type check rejected the first
/// five (T071), and the closure check that replaced it rejected the last, since it compared the
/// closure's parameter the wrong way round.
#[test]
fn generic_argument_of_the_same_representation_is_accepted() {
    let max = "module tool;
fn max<T>(a: T, b: T) -> T { if a > b { return a; } return b; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let n: u64 = 7;
    let m: u64 = max(0, n);
    return 0 - m.as_i64();
}
";
    let first = "module tool;
fn first<T>(a: T, b: T) -> T { return a; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let n: u64 = 7;
    let m: u64 = first(n, 5);
    let k: u64 = first(5, n);
    return 0 - (m.as_i64() * 10 + k.as_i64());
}
";
    let tuple = "module tool;
fn snd<T>(a: T, b: T) -> T { return b; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let p: (u64, u64) = (3, 4);
    let q: (u64, u64) = snd((1, 2), p);
    let (a, b) = q;
    return 0 - (a.as_i64() * 10 + b.as_i64());
}
";
    let none_in_tuple = "module tool;
fn g<T>(p: (Option<T>, T)) -> T {
    let (o, d) = p;
    match o {
        Some(v) => { return v; },
        None => { return d; },
    }
    return d;
}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    return 0 - g((None, 5));
}
";
    let none_local = "module tool;
fn or_default<T>(o: Option<T>, d: T) -> T {
    match o {
        Some(v) => { return v; },
        None => { return d; },
    }
    return d;
}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let o = None;
    return 0 - or_default(o, 5);
}
";
    let none_to_closure = "module tool;
fn apply<T>(x: T, f: Fn(T) -> i64) -> i64 { return f(x); }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let c = fn(o: Option<i64>) -> i64 {
        match o {
            Some(v) => { return v; },
            None => { return 7; },
        }
        return 0;
    };
    return 0 - apply(None, c);
}
";
    assert_eq!(neg(max), 7);
    assert_eq!(neg(first), 75);
    assert_eq!(neg(tuple), 34);
    assert_eq!(neg(none_in_tuple), 5);
    assert_eq!(neg(none_local), 5);
    assert_eq!(neg(none_to_closure), 7);
}

/// A difference in signedness passes only where a literal bound the type parameter. Where a
/// concrete argument bound it, a value of the other signedness fits no typing of the call, and it
/// is T071: `max(a, b)` with `a: u32` and `b: i32` compiled, its instance reading the `i32` as a
/// `u32`, and so did `g(a, (5, n, 6))` with `a: i64` and `n: u64`, whose tuple main laid out at
/// the default widths (300647711220). With `b: u32`, or `a: u64`, the call fits, and the literals
/// beside the `u64` are narrowed to the instance's `i32` parts.
#[test]
fn generic_argument_of_the_other_signedness_fits_only_a_literal_binding() {
    let max = "module tool;
fn max<T>(a: T, b: T) -> T { if a > b { return a; } return b; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let a: u32 = 1;
    let b: TYPE = 3;
    let r: u32 = max(a, b);
    return 0 - r.as_i64();
}
";
    let mixed = "module tool;
fn g<T>(a: T, t: (i32, T, i32)) -> i64 {
    let (x, y, z) = t;
    return x.as_i64() * 100 + y.as_i64() * 10 + z.as_i64();
}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let a: TYPE = 0;
    let n: u64 = 7;
    return 0 - g(a, (5, n, 6));
}
";
    assert_eq!(codes_of(&max.replace("TYPE", "i32")), vec!["T071"]);
    assert_eq!(codes_of(&mixed.replace("TYPE", "i64")), vec!["T071"]);
    assert_eq!(neg(&max.replace("TYPE", "u32")), 3);
    assert_eq!(neg(&mixed.replace("TYPE", "u64")), 576);
}

/// A closure inside a generic construct is checked as one at the top level is: inside a generic
/// function's tuple or `Option` argument, a generic record's field (inferred or annotated), or a
/// generic enum's payload. The instance passes the closure's arguments in, so a closure's own
/// parameter type is the slot they must fit. Each misfit here compiled and read its `(i32, i64)`
/// argument at `(i64, i64)` offsets, returning 171798691841 once the argument was laid out at its
/// slot's widths (main returned 1, as it laid the argument out at the default widths too). Each
/// is now T071; the closure with the slot's parameter types reads back 1.
#[test]
fn closure_inside_a_generic_construct_is_checked() {
    let tuple = "module tool;
fn apply<T>(p: (Fn((i32, i64)) -> T, i64), t: (i32, i64)) -> T {
    let (f, k) = p;
    return f(t);
}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let c = fn(q: PARAM) -> i64 { let (a, b) = q; return a.as_i64(); };
    return 0 - apply((c, 0), (1, 40));
}
";
    let option = "module tool;
fn run<T>(o: Option<Fn((i32, i64)) -> T>, t: (i32, i64), d: T) -> T {
    match o {
        Some(f) => { return f(t); },
        None => { return d; },
    }
    return d;
}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let c = fn(q: PARAM) -> i64 { let (a, b) = q; return a.as_i64(); };
    return 0 - run(Some(c), (1, 40), 0);
}
";
    let field = "module tool;
record Holder<T> { f: Fn((i32, i64)) -> T }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let c = fn(q: PARAM) -> i64 { let (a, b) = q; return a.as_i64(); };
    let h BINDING = Holder { f: c };
    let g = h.f;
    let t: (i32, i64) = (1, 40);
    return 0 - g(t);
}
";
    let payload = "module tool;
enum K<T> { V(Fn((i32, i64)) -> T), N }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let c = fn(q: PARAM) -> i64 { let (a, b) = q; return a.as_i64(); };
    let k: K<i64> = K::V(c);
    let t: (i32, i64) = (1, 40);
    match k {
        K::V(f) => { return 0 - f(t); },
        K::N => { return 0; },
    }
    return 0;
}
";
    let inferred = field.replace("BINDING", "");
    let annotated = field.replace("BINDING", ": Holder<i64>");
    for template in [tuple, option, &inferred, &annotated, payload] {
        let misfit = template.replace("PARAM", "(i64, i64)");
        assert_eq!(codes_of(&misfit), vec!["T071"], "{misfit}");
        let fit = template.replace("PARAM", "(i32, i64)");
        assert_eq!(neg(&fit), 1, "{fit}");
    }
}

/// A generic argument whose parameter type mentions a function type is inferred with no slot (a
/// closure in it binds a row variable that a slot would preempt), so the literals beside the
/// closure kept the `i64` default: `g((c, (1, 40)), 0)` for `p: (Fn(i64) -> i64, (i32, i64))` laid
/// the inner tuple out as `(i64, i64)` and returned 171798691940. They are narrowed once the
/// instance is known, as any argument's literals are.
#[test]
fn literal_beside_a_closure_in_a_generic_argument_is_narrowed() {
    let src = "module tool;
fn g<T>(p: (Fn(i64) -> i64, (i32, i64)), x: T) -> i64 {
    let (f, t) = p;
    let (a, b) = t;
    return f(a.as_i64() * 100 + b);
}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let c = fn(v: i64) -> i64 { return v; };
    return 0 - g((c, (1, 40)), 0);
}
";
    assert_eq!(neg(src), 140);
}

/// A generic record's field whose declared type mentions a type parameter was pinned only under an
/// annotation that names the instance. Built without one, it kept the widths it was typed with:
/// `P { t: (1, 40) }` for `record P<T> { t: (i32, T) }` laid the tuple out as `(i64, i64)`, and the
/// read of `p.t` returned 171798691940, whether the field itself or another field bound `T`. It is
/// now fitted to the instance once the construction's bindings are known.
#[test]
fn generic_record_field_is_fitted_to_the_instance() {
    let own = "module tool;
record P<T> { t: (i32, T) }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let p = P { t: (1, 40) };
    let q = p.t;
    let (a, b) = q;
    return 0 - (a.as_i64() * 100 + b);
}
";
    let other = "module tool;
record P<T> { t: (i32, T), u: T }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let k: i64 = 0;
    let p = P { t: (1, 40), u: k };
    let q = p.t;
    let (a, b) = q;
    return 0 - (a.as_i64() * 100 + b + p.u);
}
";
    assert_eq!(neg(own), 140);
    assert_eq!(neg(other), 140);
}

/// A part of a generic record's field that the instance does not read alike is T071, as a concrete
/// field's mismatch is. A `bool` in the `i32` part compiled without a diagnostic. A `u32` field
/// beside a literal that bound `T` first builds the literal's `i64` instance, as a generic call
/// does (X-M7), so the 4-byte value sat in an 8-byte field and `p.b` read 4 bytes past it. Main
/// returned 7 here only because those bytes were still zero: with another `Pair` built after it,
/// `p.b` took that `Pair`'s first bytes as its high half. The twin with the `u32` first builds
/// `Pair<u32>`, and its literal is narrowed to it.
#[test]
fn generic_record_field_the_instance_does_not_read_alike_is_rejected() {
    let bool_part = "module tool;
record P<T> { t: (i32, T) }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let p = P { t: (true, 40) };
    return 0 - 1;
}
";
    let literal_first = "module tool;
record Pair<T> { a: T, b: T }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let n: u32 = 7;
    let p = Pair { a: 5, b: n };
    return 0 - p.b;
}
";
    let concrete_first = "module tool;
record Pair<T> { a: T, b: T }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let n: u32 = 7;
    let p = Pair { a: n, b: 5 };
    let x: u32 = p.b;
    return 0 - (p.a.as_i64() * 10 + x.as_i64());
}
";
    // Unlike a generic call, a record does not let a concrete type nested in a later field replace
    // a literal's binding: `f(5, s)` for `f<T>(a: T, o: Option<T>)` builds `f<i32>`.
    let nested_after = "module tool;
record R<T> { a: T, o: Option<T> }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let x: i32 = 5;
    let s: Option<i32> = Some(x);
    let r = R { a: 5, o: s };
    return 0 - 1;
}
";
    assert_eq!(codes_of(bool_part), vec!["T071"]);
    assert_eq!(codes_of(literal_first), vec!["T071"]);
    assert_eq!(codes_of(nested_after), vec!["T071"]);
    assert_eq!(neg(concrete_first), 75);
}

/// The same for a generic enum's payload: built with no expected instance, `B::V((1, 40))` for
/// `V((i32, T))` laid the tuple out as `(i64, i64)`, and the `match` returned 171798691940. Under a
/// slot that names the instance it was already pinned.
#[test]
fn generic_enum_payload_is_fitted_to_the_instance() {
    let src = "module tool;
enum B<T> { V((i32, T)), N }
fn get(b: B<i64>) -> i64 {
    match b {
        B::V(q) => { let (a, c) = q; return a.as_i64() * 100 + c; },
        B::N => { return 0; },
    }
    return 0;
}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let b = B::V((1, 40));
    return 0 - get(b);
}
";
    assert_eq!(neg(src), 140);
}

/// A closure's parameter and return annotations are held to the arity rule every other written
/// type is held to (T231). Resolved raw, `fn(o: Option) -> i64` typed a value that may carry a
/// payload as an enum without type arguments, which a generic call accepts in any instance's place
/// as a tag-only cell: `or_default(o, 7)` inside, given a `Some(5)` built as an `Option<i32>`, read
/// the 4-byte payload as 8 bytes and returned 4294967301. It is T231 now, with T071 for the closure
/// argument whose parameter is that type; the closure annotated `Option<i32>` reads back.
#[test]
fn closure_annotation_without_type_arguments_is_rejected() {
    let template = "module tool;
fn apply<T>(x: T, f: Fn(T) -> i64) -> i64 { return f(x); }
fn or_default<T>(o: Option<T>, d: T) -> T {
    match o {
        Some(v) => { return v; },
        None => { return d; },
    }
    return d;
}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let x: i32 = 5;
    let s: Option<i32> = Some(x);
    let c = fn(o: OPTION) -> i64 { return or_default(o, 7).as_i64(); };
    return 0 - apply(s, c);
}
";
    let ret = "module tool;
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let c = fn(v: i64) -> Option { return None; };
    return 0 - 1;
}
";
    assert_eq!(
        codes_of(&template.replace("OPTION", "Option")),
        vec!["T231", "T071"]
    );
    assert_eq!(codes_of(ret), vec!["T231"]);
    assert_eq!(neg(&template.replace("OPTION", "Option<i32>")), 5);
}

/// A generic construct's part is pinned once the parts written before it bind the type
/// parameters its type mentions, as a generic function's argument is. Before, a generic record's
/// field or a generic enum's payload was pinned only under an annotation that names the instance,
/// so an inline `Some(5)` in `R { a: x, o: Some(5) }` for `record R<T> { a: T, o: Option<T> }`
/// with `x: i32` was built at `Option<i64>`; main read it back as 5 only because the narrow part
/// was the cell's last, and the previous change rejected it (T071). With the part that binds `T`
/// written after it, the `Some` is still built before `T` is known, so it is still T071, as the
/// same order is for a generic call.
#[test]
fn generic_construct_part_is_pinned_once_earlier_parts_bind_it() {
    let get = "fn get(o: Option<i32>) -> i64 {
    match o {
        Some(v) => { return v.as_i64(); },
        None => { return 0; },
    }
    return 0;
}
";
    let record = format!(
        "module tool;
record R<T> {{ a: T, o: Option<T> }}
{get}pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {{
    let x: i32 = 2;
    let r = R {{ FIELDS }};
    return 0 - get(r.o);
}}
"
    );
    let payload = format!(
        "module tool;
enum E<T> {{ V(T, Option<T>), N }}
{get}pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {{
    let x: i32 = 2;
    let e = E::V(x, Some(5));
    match e {{
        E::V(a, o) => {{ return 0 - get(o); }},
        E::N => {{ return 0; }},
    }}
    return 0;
}}
"
    );
    let payload_first = "module tool;
enum F<T> { V(Option<T>, T), N }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let x: i32 = 2;
    let e = F::V(Some(5), x);
    return 0 - 1;
}
";
    assert_eq!(neg(&record.replace("FIELDS", "a: x, o: Some(5)")), 5);
    assert_eq!(
        codes_of(&record.replace("FIELDS", "o: Some(5), a: x")),
        vec!["T071"]
    );
    assert_eq!(neg(&payload), 5);
    assert_eq!(codes_of(payload_first), vec!["T071"]);
}

/// A generic enum's payload whose type parameter a literal bound first is read by the literal's
/// `i64` instance, as a generic call's argument and a generic record's field are (X-M7), so an
/// `i32` beside it does not fit its 8-byte slot: `PE::P(5, x)` is T071. Main read it back as 57
/// only because the cell is allocated at the instance's size and the slot's high bytes were still
/// zero. With the `i32` first, `T` is `i32` and the literal is pinned to it.
#[test]
fn literal_first_generic_enum_payload_is_rejected() {
    let template = "module tool;
enum PE<T> { P(T, T), N }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let x: i32 = 7;
    let e = PE::P(ARGS);
    match e {
        PE::P(a, b) => { return 0 - (a.as_i64() * 10 + b.as_i64()); },
        PE::N => { return 0; },
    }
    return 0;
}
";
    assert_eq!(codes_of(&template.replace("ARGS", "5, x")), vec!["T071"]);
    assert_eq!(neg(&template.replace("ARGS", "x, 5")), 75);
}

/// A generic enum's payload whose type holds a function type is pinned like any other payload. A
/// generic function leaves such a slot unpinned, since a closure's effect row binds the function's
/// row variable, and that filter also reached a generic enum with no instance in view, which binds
/// no row variable (E011). So `W::F((1, 40, f), 7)` for `F((i32, i64, Fn(i64) -> i64), T)` laid the
/// tuple out as `(i64, i64, _)` and read 171798691940, an `[i32; 2]` beside a closure read 10, and
/// a bare `None` in an `Option<Fn(i64) -> i64>` payload was T071, all as on main. An earlier step
/// of this change pinned the three by the payload types, and the progressive pin had dropped them.
#[test]
fn function_typed_payload_of_a_generic_enum_is_pinned() {
    let program = |payload: &str, construct: &str, read: &str| {
        format!(
            "module tool;
enum W<T> {{ F({payload}, T), N }}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {{
    let f = fn(x: i64) -> i64 {{ return x; }};
    let w = W::F({construct}, 7);
    match w {{
        W::F(t, k) => {{
{read}
        }},
        W::N => {{ return 0; }},
    }}
    return 0;
}}
"
        )
    };
    let tuple = program(
        "(i32, i64, Fn(i64) -> i64)",
        "(1, 40, f)",
        "            let (a, b, g) = t;
            return 0 - (a.as_i64() * 100 + b);",
    );
    let array = program(
        "([i32; 2], Fn(i64) -> i64)",
        "([1, 2], f)",
        "            let (arr, g) = t;
            return 0 - (arr[0].as_i64() * 10 + arr[1].as_i64());",
    );
    let none = program(
        "Option<Fn(i64) -> i64>",
        "None",
        "            return 0 - k;",
    );
    assert_eq!(neg(&tuple), 140);
    assert_eq!(neg(&array), 12);
    assert_eq!(neg(&none), 7);
}

/// An out-of-range literal in a generic part is reported once. The part is narrowed where it is
/// inferred (a pin) and again where it is fitted to the instance, and the second narrowing reported
/// it again: `g(x, 0 - 5000000000)` with `x: i32` was T071 twice (once on main), and an earlier
/// step of this change did the same for an annotated record field and enum payload (main ran the
/// payload). So did a tuple's element narrowed again at its generic argument or its `let` (T071
/// T071, T071 T041; main compiled both). Each narrowing now reports only at a span with no error
/// yet (`report_once`).
#[test]
fn out_of_range_literal_in_a_generic_part_is_reported_once() {
    let call = "module tool;
fn g<T>(a: T, b: T) -> i64 { return 1; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let x: i32 = 1;
    return 0 - g(x, 0 - LIT);
}
";
    let field = "module tool;
record Hold<T> { v: T }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let h: Hold<i32> = Hold { v: 0 - LIT };
    return 0 - 1;
}
";
    let payload = "module tool;
enum G<T> { V(T), N }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let e: G<i32> = G::V(0 - LIT);
    return 0 - 1;
}
";
    let tuple_argument = "module tool;
fn g<T>(a: T, t: (T, i64)) -> i64 { return 1; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let x: i32 = 1;
    return 0 - g(x, (0 - LIT, 7));
}
";
    let tuple_let = "module tool;
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let t: (i32, i64) = (0 - LIT, 7);
    return 0 - 1;
}
";
    for template in [call, field, payload, tuple_argument, tuple_let] {
        let src = template.replace("LIT", "5000000000");
        assert_eq!(codes_of(&src), vec!["T071"], "{src}");
        assert_eq!(neg(&template.replace("LIT", "5")), 1);
    }
}

/// An out-of-range literal is reported though its value is typed `Type::Error` with no diagnostic.
/// `Either::L(7)` leaves `B` unbound, so `r` in the `Either::R(r)` arm has that type, and
/// `let y: i32 = r + 5000000000;` was T041 on main. An earlier step of this change skipped every
/// value typed `Type::Error` when it narrowed, to report a rejected one once, so the literal went
/// unreported and the backend panicked on the operand it could not lower. `b + 5000000000` with
/// `b: bool` lost its T041 the same way. Both keep main's codes.
#[test]
fn out_of_range_literal_beside_an_unreported_error_is_reported() {
    let either = "module tool;
enum Either<A, B> { L(A), R(B), N }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let e = Either::L(7);
    match e {
        Either::L(a) => { return 0 - a; },
        Either::R(r) => {
            let y: i32 = r + 5000000000;
            return 0 - y.as_i64();
        },
        Either::N => { return 0; },
    }
    return 0;
}
";
    let bool_operand = "module tool;
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let b: bool = true;
    let x: i32 = b + 5000000000;
    return 0 - 1;
}
";
    assert_eq!(codes_of(either), vec!["T041"]);
    assert_eq!(codes_of(bool_operand), vec!["T054", "T041"]);
}

/// IR-01 e: the `Type::Error` entry's other source in `tests/attack/KNOWN_GAPS.md`, a type
/// parameter that no payload binds, types `r` in the `R` arm as nothing the backend can lower, so
/// `r + 1` reached the emitter as an addition on a unit operand and its catch-all panicked
/// ("unsupported binary op Add for type Unit"); no test program could pin it while it crashed.
/// The backend refuses it with Y002 at the operation. `r == 1` never panicked, since the table
/// compares any i32-represented value, but it emitted an `i32.eq` of the unit's i32 placeholder
/// and an i64, which passed `check` and failed wasm validation when run; `r == x` for an `i32` `x`
/// validated and compared the placeholder. An operation on a unit operand, or on operands of two
/// value types, is refused too (L1 review 1). The missing diagnostic at the type argument itself
/// stays open in that entry.
#[test]
fn operation_on_an_unbound_type_parameter_is_refused_by_the_backend() {
    let template = "module tool;
enum Either<A, B> { L(A), R(B) }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let e = Either::L(7);
    let x: i32 = 5;
    match e {
        Either::L(l) => { return 0; },
        Either::R(r) => {
            let y = OPERATION;
            return 0;
        },
    }
    return 0;
}
";
    for operation in ["r + 1", "r == 1", "r == x"] {
        let src = template.replace("OPERATION", operation);
        assert_eq!(codes_of(&src), vec!["Y002"], "`{operation}`");
    }
}

/// A slot whose type parameter a literal bound is compared as the instance is built, at the `i64`
/// default, through every type: `count(0, arr)` for `xs: &[T]` with `arr: [i32; 3]` passed the
/// literal's `&[i64]` slot (the fallback compared it with the literal still in it), and the
/// instance read the array's first element as the slice's length (7). The borrowed array binds
/// `T` to `i32` and reads back its length.
#[test]
fn slot_bound_by_a_literal_is_compared_at_the_default() {
    let template = "module tool;
fn count<T>(d: T, xs: &[T]) -> i64 {
    let n: u32 = xs.len();
    return n.as_i64();
}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let arr: [i32; 3] = [7, 8, 9];
    return 0 - count(0, ARR);
}
";
    assert_eq!(codes_of(&template.replace("ARR", "arr")), vec!["T071"]);
    assert_eq!(neg(&template.replace("ARR", "&arr")), 3);
}

/// A function value whose return type a literal bound returns the `i64` its instance built, so it
/// does not pass for an `i32` return: `apply0(d, g)` with `d: i32` and `g` from `constf(7, c)`
/// trapped at the indirect call. It is T071; with `d: i64` it reads back.
#[test]
fn function_value_with_a_literal_typed_return_is_checked() {
    let template = "module tool;
fn constf<T>(x: T, f: Fn() -> i64) -> Fn() -> T { return f; }
fn apply0<T>(d: T, f: Fn() -> T) -> T { return f(); }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let c = fn() -> i64 { return 5; };
    let g = constf(7, c);
    let d: TYPE = 1;
    let r: TYPE = apply0(d, g);
    return 0 - r.as_i64();
}
";
    assert_eq!(codes_of(&template.replace("TYPE", "i32")), vec!["T071"]);
    assert_eq!(neg(&template.replace("TYPE", "i64")), 5);
}

/// A part of a function type that a literal typed reads alike at `u64`, which holds the bits of
/// the `i64` the function's instance computes, as a `u64` where a literal bound the parameter
/// does (X-M7). An earlier step of this change compared such a part at its `i64` default with
/// `type_compatible`, which rejects a `u64`, so three programs main ran correctly were T071, and
/// each reads 5 again: `apply0(d, g)` with `d: u64` and `g` from `constf(7, c)`, the same `g`
/// stored in a generic record's `Fn() -> T` field, and a `u64` closure stored in
/// `record H<T> { d: T, f: Fn(T) -> i64 }` beside a literal that bound `T`. An `i32` closure there
/// is still T071: the instance passes it an `i64`.
#[test]
fn literal_typed_part_of_a_function_reads_alike_at_u64() {
    let apply = "module tool;
fn constf<T>(x: T, f: Fn() -> i64) -> Fn() -> T { return f; }
fn apply0<T>(d: T, f: Fn() -> T) -> T { return f(); }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let c = fn() -> i64 { return 5; };
    let g = constf(7, c);
    let d: u64 = 1;
    let r: u64 = apply0(d, g);
    return 0 - r.as_i64();
}
";
    let field = "module tool;
record H<T> { d: T, f: Fn() -> T }
fn constf<T>(x: T, f: Fn() -> i64) -> Fn() -> T { return f; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let c = fn() -> i64 { return 5; };
    let g = constf(7, c);
    let d: u64 = 1;
    let h = H { d: d, f: g };
    let k = h.f;
    let r: u64 = k();
    return 0 - r.as_i64();
}
";
    let parameter = "module tool;
record H<T> { d: T, f: Fn(T) -> i64 }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let c = fn(v: TYPE) -> i64 { return v.as_i64(); };
    let h = H { d: 5, f: c };
    let k = h.f;
    return 0 - k(h.d);
}
";
    assert_eq!(neg(apply), 5);
    assert_eq!(neg(field), 5);
    assert_eq!(neg(&parameter.replace("TYPE", "u64")), 5);
    assert_eq!(codes_of(&parameter.replace("TYPE", "i32")), vec!["T071"]);
}

/// A function value whose return a literal typed is the `i64` its instance built, so it is a value
/// typed by a literal it is not wherever a slot narrows it, as a local bound by `let n = 5;` is.
/// Passed to a resolved call's `Fn() -> i32` parameter, bound by `let k: Fn() -> i32 = g;` or
/// returned as an `Fn() -> i32`, it was read as an `i32` and trapped at the indirect call, on main
/// too. It is now rejected with the site's own code (T071, T041, T049), and so is one whose
/// parameter a literal typed (`mkp(7, c)` bound as an `Fn(i32) -> i64`). A binding that is never
/// called is rejected too, where main ran it: the rule is per value, failing closed. At `i64` and
/// `u64`, which read its bits alike, each reads back 5.
#[test]
fn function_value_typed_by_a_literal_is_rejected_at_a_narrow_slot() {
    let call = "module tool;
fn constf<T>(x: T, f: Fn() -> i64) -> Fn() -> T { return f; }
fn apply(f: Fn() -> TYPE) -> TYPE { return f(); }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let c = fn() -> i64 { return 5; };
    let g = constf(7, c);
    let r: TYPE = apply(g);
    return 0 - r.as_i64();
}
";
    let binding = "module tool;
fn constf<T>(x: T, f: Fn() -> i64) -> Fn() -> T { return f; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let c = fn() -> i64 { return 5; };
    let g = constf(7, c);
    let k: Fn() -> TYPE = g;
    let r: TYPE = k();
    return 0 - r.as_i64();
}
";
    let returned = "module tool;
fn constf<T>(x: T, f: Fn() -> i64) -> Fn() -> T { return f; }
fn mk() -> Fn() -> TYPE {
    let c = fn() -> i64 { return 5; };
    let g = constf(7, c);
    return g;
}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let k = mk();
    let r: TYPE = k();
    return 0 - r.as_i64();
}
";
    let parameter = "module tool;
fn mkp<T>(x: T, f: Fn(i64) -> i64) -> Fn(T) -> i64 { return f; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let c = fn(a: i64) -> i64 { return a + 1; };
    let k: Fn(TYPE) -> i64 = mkp(7, c);
    let y: TYPE = 4;
    return 0 - k(y);
}
";
    let never_called = "module tool;
fn constf<T>(x: T, f: Fn() -> i64) -> Fn() -> T { return f; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let c = fn() -> i64 { return 5; };
    let g = constf(7, c);
    let k: Fn() -> TYPE = g;
    return 0 - 5;
}
";
    for (template, code) in [
        (call, "T071"),
        (binding, "T041"),
        (returned, "T049"),
        (parameter, "T041"),
        (never_called, "T041"),
    ] {
        assert_eq!(codes_of(&template.replace("TYPE", "i32")), vec![code]);
        assert_eq!(neg(&template.replace("TYPE", "i64")), 5);
        assert_eq!(neg(&template.replace("TYPE", "u64")), 5);
    }
}

// ── a value typed by a literal it is not ────────────────────────────────────

/// A local bound by `let n = 7;` has an integer literal's type, but its value lowers at the `i64`
/// default, so narrowing it to an `i32` payload would store 8 bytes into the 4-byte slot (a
/// module that does not validate). It is rejected, naming the fix; the annotated twin reads back.
#[test]
fn literal_typed_local_in_a_narrow_payload_is_rejected() {
    let template = "module tool;
enum E { V(i32, i64), N }
fn get(e: E) -> i64 {
    match e {
        E::V(a, b) => { return a.as_i64() * 100 + b; },
        E::N => { return 0; },
    }
    return 0;
}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let n BINDING = 7;
    return 0 - get(E::V(n, 40));
}
";
    assert_eq!(codes_of(&template.replace("BINDING", "")), vec!["T071"]);
    assert_eq!(neg(&template.replace("BINDING", ": i32")), 740);
}

/// The tuple form of the same mistake returned a wrong value rather than an invalid module: the
/// element was laid out at 8 bytes while `let (a, b) = t` read the slot's widths.
#[test]
fn literal_typed_local_in_a_narrow_tuple_element_is_rejected() {
    let template = "module tool;
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let n BINDING = 5;
    let t: (i32, i64) = (n, 40);
    let (a, b) = t;
    return 0 - (a.as_i64() * 100 + b);
}
";
    assert_eq!(codes_of(&template.replace("BINDING", "")), vec!["T071"]);
    assert_eq!(neg(&template.replace("BINDING", ": i32")), 540);
}

/// A record field's value is a part of the construct too: it was laid out at 8 bytes in the
/// 4-byte field, so `s.b` read `40 << 32` beside it.
#[test]
fn literal_typed_local_in_a_narrow_record_field_is_rejected() {
    let template = "module tool;
record S { a: i32, b: i64 }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let n BINDING = 5;
    let s: S = S { a: n, b: 40 };
    return 0 - (s.a.as_i64() * 100 + s.b);
}
";
    assert_eq!(codes_of(&template.replace("BINDING", "")), vec!["T071"]);
    assert_eq!(neg(&template.replace("BINDING", ": i32")), 540);
}

/// A call whose type is an integer literal's (`id(5)` binds `T` to the literal) is rejected the
/// same way; an `i64` payload has the value's own width and takes it unchanged.
#[test]
fn literal_typed_call_in_a_narrow_payload_is_rejected() {
    let template = "module tool;
enum E { V(SLOT, i64), N }
fn id<T>(x: T) -> T { return x; }
fn get(e: E) -> i64 {
    match e {
        E::V(a, b) => { return a.as_i64() * 100 + b; },
        E::N => { return 0; },
    }
    return 0;
}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    return 0 - get(E::V(id(5), 40));
}
";
    assert_eq!(codes_of(&template.replace("SLOT", "i32")), vec!["T071"]);
    assert_eq!(neg(&template.replace("SLOT", "i64")), 540);
}

/// Each `(template, codes, annotation, value)`: the template with `BINDING` removed must give
/// exactly `codes`, and with `BINDING` replaced by `annotation` must compile and return `value`.
fn assert_rejected_beside_annotated_twin(cases: &[(&str, &[&str], &str, i64)]) {
    for (template, codes, annotation, value) in cases {
        let untyped = template.replace("BINDING", "");
        assert_eq!(codes_of(&untyped), codes.to_vec(), "{untyped}");
        let typed = template.replace("BINDING", annotation);
        assert_eq!(neg(&typed), *value, "{typed}");
    }
}

/// A local bound by `let n = 5;` narrowed to a 4-byte slot outside a construct, too: at a call
/// argument, an annotated `let`, a return, an array element, or beside an `i32` operand. Each was
/// retyped while its value stayed 8 bytes, so the module compiled and the engine refused it, with
/// no diagnostic naming the cause. Each is now the site's own code (T071 for an argument, T041 for
/// a `let`, T049 for a return, T054 or T055 for an operand); the annotated twin reads back.
#[test]
fn literal_typed_binding_is_rejected_wherever_it_is_narrowed() {
    assert_rejected_beside_annotated_twin(&[
        (
            "module tool;
fn f(x: i32) -> i64 { return x.as_i64(); }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let n BINDING = 5;
    return 0 - f(n);
}
",
            &["T071"],
            ": i32",
            5,
        ),
        (
            "module tool;
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let n BINDING = 5;
    let m: i32 = n;
    return 0 - m.as_i64();
}
",
            &["T041"],
            ": i32",
            5,
        ),
        (
            "module tool;
fn r() -> i32 {
    let n BINDING = 5;
    return n;
}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    return 0 - r().as_i64();
}
",
            &["T049"],
            ": i32",
            5,
        ),
        (
            "module tool;
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let n BINDING = 5;
    let a: [i32; 2] = [n, 1];
    return 0 - (a[0].as_i64() * 10 + a[1].as_i64());
}
",
            &["T041"],
            ": i32",
            51,
        ),
        (
            "module tool;
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let n BINDING = 5;
    let x: i32 = 3;
    let s: i32 = x + n;
    return 0 - s.as_i64();
}
",
            &["T054"],
            ": i32",
            8,
        ),
        (
            "module tool;
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let n BINDING = 5;
    let x: i32 = 5;
    if x == n {
        return 0 - 1;
    }
    return 0 - 2;
}
",
            &["T055"],
            ": i32",
            1,
        ),
    ]);
}

/// The compound form gave wrong values rather than refused modules: `let p = (5, 6);` binds
/// `(i64, i64)` storage under a literal tuple type, which every narrow tuple slot accepted, so its
/// readers took `(5, 0)` at the slot's offsets (and a narrow array, `[1, 0]`; a generic enum, its
/// `i64` instance). Before the fix each compiled: 500 at an argument, a `let`, a return, an
/// assignment and a record field, 5040 in a payload and in a tuple element, 10 for the array and
/// 171798692140 for the enum. Each is now the site's own code; the annotated twin reads back. The
/// rule is per value, not per read: an `Option` local whose only narrow part is its last one read
/// back right (5) by the little-endian layout, and is rejected too, failing closed.
#[test]
fn literal_typed_compound_binding_is_rejected_wherever_it_is_narrowed() {
    let pair =
        "fn f(t: (i32, i32)) -> i64 { let (a, b) = t; return a.as_i64() * 100 + b.as_i64(); }\n";
    let main = |prelude: &str, body: &str| {
        format!(
            "module tool;\n{prelude}pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {{\n    let p BINDING = (5, 6);\n{body}\n}}\n"
        )
    };
    let read = "    let (a, b) = q;\n    return 0 - (a.as_i64() * 100 + b.as_i64());";
    let argument = main(pair, "    return 0 - f(p);");
    let let_annotation = main("", &format!("    let q: (i32, i32) = p;\n{read}"));
    let assignment = main(
        "",
        &format!("    let mut q: (i32, i32) = (0, 0);\n    q = p;\n{read}"),
    );
    let record_field = main(
        "record R { t: (i32, i32) }\n",
        &format!("    let r = R {{ t: p }};\n    let q = r.t;\n{read}"),
    );
    let payload = main(
        "enum E { V((i32, i32), i64), N }
fn get(e: E) -> i64 {
    match e {
        E::V(q, r) => { let (a, b) = q; return a.as_i64() * 1000 + b.as_i64() * 100 + r; },
        E::N => { return 0; },
    }
    return 0;
}
",
        "    return 0 - get(E::V(p, 40));",
    );
    let tuple_element = main(
        "",
        "    let t: ((i32, i32), i64) = (p, 40);
    let (q, r) = t;
    let (a, b) = q;
    return 0 - (a.as_i64() * 1000 + b.as_i64() * 100 + r);",
    );
    let ret = "module tool;
fn mk() -> (i32, i32) {
    let p BINDING = (5, 6);
    return p;
}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let (a, b) = mk();
    return 0 - (a.as_i64() * 100 + b.as_i64());
}
";
    let array = "module tool;
fn f(arr: [i32; 2]) -> i64 { return arr[0].as_i64() * 10 + arr[1].as_i64(); }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let a BINDING = [1, 2];
    return 0 - f(a);
}
";
    let generic_enum = "module tool;
enum G<T> { V(T, i64), N }
fn get(e: G<i32>) -> i64 {
    match e {
        G::V(x, y) => { return x.as_i64() * 100 + y; },
        G::N => { return 0; },
    }
    return 0;
}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let e BINDING = G::V(3, 40);
    return 0 - get(e);
}
";
    let option = "module tool;
fn f(o: Option<i32>) -> i64 {
    match o {
        Some(v) => { return v.as_i64(); },
        None => { return 0; },
    }
    return 0;
}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let o BINDING = Some(5);
    return 0 - f(o);
}
";
    assert_rejected_beside_annotated_twin(&[
        (&argument, &["T071"], ": (i32, i32)", 506),
        (&let_annotation, &["T041"], ": (i32, i32)", 506),
        (ret, &["T049"], ": (i32, i32)", 506),
        (&assignment, &["T045"], ": (i32, i32)", 506),
        (&record_field, &["T071"], ": (i32, i32)", 506),
        (&payload, &["T071"], ": (i32, i32)", 5640),
        (&tuple_element, &["T071"], ": (i32, i32)", 5640),
        (array, &["T071"], ": [i32; 2]", 12),
        (generic_enum, &["T071"], ": G<i32>", 340),
        (option, &["T071"], ": Option<i32>", 5),
    ]);
}

/// Remediation defect ST-1: a `Result` is held to the per-value rule too, of either spelling. It was exempt while the
/// `Ok`/`Err` shortcut typed its payload with no slot; with the payload typed by its slot, a
/// `Result` that reaches a narrow slot with a literal-typed part was built where no slot was
/// known, and was read at the slot's offsets: `(5, 6)` read back as `5 + (6 << 32)`'s parts. Each
/// is now the site's own code (T071 for an argument, T041 for a `let`, T049 for a return, and
/// T041 for a generic instance's result under a `let`); the annotated twin reads back. A scalar
/// payload read back right by the little-endian layout, and is rejected too, failing closed, as
/// an `Option`'s is.
#[test]
fn literal_typed_result_binding_is_rejected_wherever_it_is_narrowed() {
    let read = "fn f(r: Result<(i32, i32), i64>) -> i64 {
    match r {
        Ok(t) => { let (a, b) = t; return a.as_i64() * 100 + b.as_i64(); },
        Err(e) => { return 999; },
    }
    return 0;
}
";
    let main = |prelude: &str, body: &str| {
        format!(
            "module tool;\n{prelude}pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {{\n{body}\n}}\n"
        )
    };
    let argument = main(
        read,
        "    let r BINDING = OK((5, 6));\n    return 0 - f(r);",
    );
    let let_annotation = main(
        read,
        "    let r BINDING = OK((5, 6));\n    let q: Result<(i32, i32), i64> = r;\n    return 0 - f(q);",
    );
    let ret = main(
        &format!(
            "{read}fn mk() -> Result<(i32, i32), i64> {{\n    let r BINDING = OK((5, 6));\n    return r;\n}}\n"
        ),
        "    return 0 - f(mk());",
    );
    let generic_result = main(
        &format!("{read}fn wrap<T>(x: T) -> Result<T, i64> {{ return OK(x); }}\n"),
        "    let p BINDING = (5, 6);\n    let q: Result<(i32, i32), i64> = wrap(p);\n    return 0 - f(q);",
    );
    let scalar = main(
        "fn g(r: Result<i32, i64>) -> i64 {
    match r {
        Ok(v) => { return v.as_i64(); },
        Err(e) => { return 999; },
    }
    return 0;
}
",
        "    let r BINDING = OK(5);\n    return 0 - g(r);",
    );
    for ok in ["Ok", "Result::Ok"] {
        let spell = |template: &str| template.replace("OK(", &format!("{ok}("));
        let (argument, let_annotation, ret, generic_result, scalar) = (
            spell(&argument),
            spell(&let_annotation),
            spell(&ret),
            spell(&generic_result),
            spell(&scalar),
        );
        assert_rejected_beside_annotated_twin(&[
            (&argument, &["T071"], ": Result<(i32, i32), i64>", 506),
            (&let_annotation, &["T041"], ": Result<(i32, i32), i64>", 506),
            (&ret, &["T049"], ": Result<(i32, i32), i64>", 506),
            (&generic_result, &["T041"], ": (i32, i32)", 506),
            (&scalar, &["T071"], ": Result<i32, i64>", 5),
        ]);
    }
}

/// A rejected value is reported once, though a second narrowing reaches it: a generic call's
/// post-inference pass, a `let` around a pinned tuple, a `let` around an operator. Each gave the
/// code twice (T071 T071, T071 T041, T054 T041).
#[test]
fn literal_typed_binding_is_reported_once() {
    let main = |prelude: &str, body: &str| {
        format!(
            "module tool;\n{prelude}pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {{\n    let n = 5;\n    let x: i32 = 1;\n{body}\n}}\n"
        )
    };
    assert_eq!(
        codes_of(&main(
            "fn g<T>(a: T, b: T) -> i64 { return 0; }\n",
            "    return 0 - g(x, n + 1);"
        )),
        vec!["T071"]
    );
    assert_eq!(
        codes_of(&main(
            "",
            "    let t: (i32, i64) = (n + 1, 2);\n    return 0 - 1;"
        )),
        vec!["T071"]
    );
    assert_eq!(
        codes_of(&main(
            "",
            "    let s: i32 = x + (n + 1);\n    return 0 - 1;"
        )),
        vec!["T054"]
    );
}

// ── a bare variant several enums declare ────────────────────────────────────

/// A unit variant that several enums declare takes the enum its slot names, as a payload variant
/// does, and is T236 with no slot to choose. It used to take the first declaring enum in a
/// `HashMap`'s iteration order, so `let e: E2 = Q;` compiled or failed (T046) from run to run;
/// sixteen compiles make that chance 2^-16 here.
#[test]
fn ambiguous_bare_unit_variant_takes_the_slot_enum() {
    let src = |binding: &str| {
        format!(
            "module tool;
enum E1 {{ P, Q }}
enum E2 {{ Q, R }}
fn code(e: E2) -> i64 {{
    match e {{
        E2::Q => {{ return 1; }},
        E2::R => {{ return 2; }},
    }}
    return 0;
}}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {{
    let e{binding} = Q;
    return 0 - code(e);
}}
"
        )
    };
    for _ in 0..16 {
        assert_eq!(neg(&src(": E2")), 1);
    }
    assert_eq!(codes_of(&src("")), vec!["T236"]);
}

// ── CF-I1: a tuple slot that mentions a type parameter is not pinned ────────

/// A generic record field typed `(M<T>, i64)` used to count as concrete, so it was pinned as the
/// expected type of `mk(1)`, whose return-type inference then bound `U` to the outer `T` and the
/// compiler panicked in `mangle_type` ("ICE: unresolved generic `T`"). Now the slot is not pinned
/// and `U` is reported as uninferable. The second code is the instance body's own mismatch under
/// the unresolved `U`.
#[test]
fn tuple_slot_mentioning_a_type_parameter_is_not_pinned() {
    let src = "module tool;
enum M<T> { Jj(T), Nn }
record R<T> { t: (M<T>, i64) }
fn mk<U>(n: i64) -> (M<U>, i64) { return (Nn, n); }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let r = R { t: mk(1) };
    return 0 - 1;
}
";
    assert_eq!(codes_of(src), vec!["T150", "T049"]);
}

// ── a `Result` carries one tag, however it was built (LT-01) ────────────────

/// LT-01, the reported reproduction verbatim. The `Ok(..)` / `Err(..)` shortcut stored
/// `is_ok = 1` for `Ok`, while a `match` reads offset 0 as the stdlib enum's variant index, where
/// `Ok` is 0, so it ran the other arm. Before the fix: 203 and 104.
#[test]
fn result_shortcut_match_runs_its_own_arm() {
    let template = "module tool;
fn get(r: Result<i32, i64>) -> i64 {
    match r {
        Ok(v) => { return 100 + v.as_i64(); },
        Err(e) => { return 200 + e; },
    }
    return 0;
}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let r: Result<i32, i64> = CTOR;
    return 0 - get(r);
}
";
    assert_eq!(neg(&template.replace("CTOR", "Ok(3)")), 103);
    assert_eq!(neg(&template.replace("CTOR", "Err(4)")), 204);
}

/// Each constructor spelling read by each reader. `get` matches; `bump` goes through `?`, so an
/// `Ok` continues and is re-wrapped as `Ok(100 + v)` and an `Err` propagates; `unwrap_or` is the
/// stdlib method, whose body is a `match`. The two spellings had two tag rules: `match` and the
/// methods read every shortcut-built value as the other variant, and `?` read every enum-built one
/// that way, taking `Result::Ok(3)` for an error and continuing past `Result::Err(4)` with 4 as
/// the value. Each row's comment gives the value before the fix; the rows that already agreed are
/// the controls.
#[test]
fn result_constructors_and_readers_agree_on_the_tag() {
    let template = "module tool;
fn get(r: Result<i64, i64>) -> i64 {
    match r {
        Ok(v) => { return 100 + v; },
        Err(e) => { return 200 + e; },
    }
    return 0;
}
fn bump(r: Result<i64, i64>) -> Result<i64, i64> {
    let v: i64 = r?;
    return Ok(100 + v);
}
fn mk() -> Result<i64, i64> {
    return CTOR;
}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    return 0 - READ;
}
";
    let rows: [(&str, &str, i64); 12] = [
        ("Ok(3)", "get(mk())", 103),                // 203
        ("Err(4)", "get(mk())", 204),               // 104
        ("Result::Ok(3)", "get(mk())", 103),        // 103
        ("Result::Err(4)", "get(mk())", 204),       // 204
        ("Ok(3)", "get(bump(mk()))", 203),          // 303
        ("Err(4)", "get(bump(mk()))", 204),         // 104
        ("Result::Ok(3)", "get(bump(mk()))", 203),  // 103: `?` propagated an `Ok`
        ("Result::Err(4)", "get(bump(mk()))", 204), // 304: `?` unwrapped an `Err`
        ("Ok(3)", "mk().unwrap_or(7)", 3),          // 7
        ("Err(4)", "mk().unwrap_or(7)", 7),         // 4: the error payload as the value
        ("Result::Ok(3)", "mk().unwrap_or(7)", 3),  // 3
        ("Result::Err(4)", "mk().unwrap_or(7)", 7), // 7
    ];
    for (ctor, read, want) in rows {
        let src = template.replace("CTOR", ctor).replace("READ", read);
        assert_eq!(neg(&src), want, "`{read}` with `mk` returning `{ctor}`");
    }
}

/// A `Result` the stdlib builds, and the stdlib's own predicates. `Option::ok_or` returns
/// `Ok(v)` / `Err(err)` built with the shortcut, which a `match` and `?` read; `is_ok` and
/// `is_err` read the tag through a `match`. Each row's comment gives the value before the fix:
/// `match` took every value `ok_or` built for the other variant, and both predicates answered the
/// opposite on both variants.
#[test]
fn result_built_by_the_stdlib_and_its_predicates_read_one_tag() {
    let template = "module tool;
fn get(r: Result<i64, i64>) -> i64 {
    match r {
        Ok(v) => { return 100 + v; },
        Err(e) => { return 200 + e; },
    }
    return 0;
}
fn via_try(o: Option<i64>) -> Result<i64, i64> {
    let v: i64 = o.ok_or(8)?;
    return Ok(v + 10);
}
fn some5() -> Option<i64> { return Some(5); }
fn none() -> Option<i64> { return None; }
fn ok3() -> Result<i64, i64> { return Ok(3); }
fn err4() -> Result<i64, i64> { return Err(4); }
fn flag(b: bool) -> i64 {
    if b { return 1; }
    return 2;
}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    return 0 - READ;
}
";
    let rows: [(&str, i64); 8] = [
        ("get(some5().ok_or(8))", 105), // 205
        ("get(none().ok_or(8))", 208),  // 108
        ("get(via_try(some5()))", 115), // 215
        ("get(via_try(none()))", 208),  // 108
        ("flag(ok3().is_ok())", 1),     // 2
        ("flag(ok3().is_err())", 2),    // 1
        ("flag(err4().is_ok())", 2),    // 1
        ("flag(err4().is_err())", 1),   // 2
    ];
    for (read, want) in rows {
        assert_eq!(neg(&template.replace("READ", read)), want, "`{read}`");
    }
}

// ── the shortcut's payload takes its slot (remediation defect ST-1) ──────────

/// Remediation defect ST-1: the `Ok(..)` / `Err(..)` shortcut types its payload against its slot, as the
/// `Result::Ok(..)` spelling does. It typed the payload with no expected type, so a compound
/// payload was laid out at its own `i64` defaults while every reader takes the slot's offsets:
/// `Ok((1, 40))` for a `Result<(i32, i64), i64>` read `b` as `40 << 32` (171798692840) where
/// `Result::Ok((1, 40))` read back 1040, and `Ok([1, 40])` for a `[i32; 2]` slot read 1000. Each
/// row is one slot position or reader, with the shortcut and the `Result::` spelling both 1040.
#[test]
fn result_shortcut_payload_takes_its_slot() {
    let read_ok = "fn read(r: Result<(i32, i64), i64>) -> i64 {
    match r {
        Ok(t) => { let (a, b) = t; return a.as_i64() * 1000 + b; },
        Err(e) => { return 999; },
    }
    return 0;
}
";
    let main = |prelude: &str, body: &str| {
        format!(
            "module tool;\n{prelude}pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {{\n{body}\n}}\n"
        )
    };
    let rows: Vec<(&str, String)> = vec![
        (
            "a return",
            main(
                &format!("{read_ok}fn mk() -> Result<(i32, i64), i64> {{ return OK((1, 40)); }}\n"),
                "    return 0 - read(mk());",
            ),
        ),
        (
            "an `Err` return",
            main(
                "fn mk() -> Result<i64, (i32, i64)> { return ERR((1, 40)); }\n",
                "    match mk() {
        Ok(v) => { return 0 - 999; },
        Err(t) => { let (a, b) = t; return 0 - (a.as_i64() * 1000 + b); },
    }
    return 0;",
            ),
        ),
        (
            "an annotated `let`",
            main(
                read_ok,
                "    let r: Result<(i32, i64), i64> = OK((1, 40));\n    return 0 - read(r);",
            ),
        ),
        (
            "an argument",
            main(read_ok, "    return 0 - read(OK((1, 40)));"),
        ),
        (
            "an array payload",
            main(
                "fn mk() -> Result<[i32; 2], i64> { return OK([1, 40]); }\n",
                "    match mk() {
        Ok(a) => { return 0 - (a[0].as_i64() * 1000 + a[1].as_i64()); },
        Err(e) => { return 0 - 999; },
    }
    return 0;",
            ),
        ),
        (
            "inside `Some`",
            main(
                "fn mk() -> Result<Option<(i32, i64)>, i64> { return OK(Some((1, 40))); }\n",
                "    match mk() {
        Ok(o) => {
            match o {
                Some(t) => { let (a, b) = t; return 0 - (a.as_i64() * 1000 + b); },
                None => { return 0 - 998; },
            }
        },
        Err(e) => { return 0 - 999; },
    }
    return 0;",
            ),
        ),
        (
            "inside another `Ok`",
            main(
                &format!(
                    "{read_ok}fn mk() -> Result<Result<(i32, i64), i64>, i64> {{ return OK(OK((1, 40))); }}\n"
                ),
                "    match mk() {
        Ok(q) => { return 0 - read(q); },
        Err(e) => { return 0 - 999; },
    }
    return 0;",
            ),
        ),
        (
            "read through `?`",
            main(
                "fn mk() -> Result<(i32, i64), i64> { return OK((1, 40)); }
fn total() -> Result<i64, i64> {
    let t = mk()?;
    let (a, b) = t;
    return OK(a.as_i64() * 1000 + b);
}
",
                "    match total() {
        Ok(v) => { return 0 - v; },
        Err(e) => { return 0 - 999; },
    }
    return 0;",
            ),
        ),
        (
            "read by `unwrap_or`",
            main(
                "fn mk() -> Result<(i32, i64), i64> { return OK((1, 40)); }\n",
                "    let t: (i32, i64) = mk().unwrap_or((7, 8));
    let (a, b) = t;
    return 0 - (a.as_i64() * 1000 + b);",
            ),
        ),
        // C3 review 1 (N5): the slot positions the first rows left unpinned. Each read
        // 171798692840 in the shortcut at the parent, beside a `Result::` twin reading 1040.
        (
            "an assignment",
            main(
                read_ok,
                "    let mut r: Result<(i32, i64), i64> = ERR(0);\n    r = OK((1, 40));\n    return 0 - read(r);",
            ),
        ),
        (
            "a record field",
            main(
                &format!("{read_ok}record H {{ r: Result<(i32, i64), i64> }}\n"),
                "    let h = H { r: OK((1, 40)) };\n    return 0 - read(h.r);",
            ),
        ),
        (
            "a generic record's field",
            main(
                &format!("{read_ok}record G<T> {{ v: T }}\n"),
                "    let g: G<Result<(i32, i64), i64> > = G { v: OK((1, 40)) };\n    return 0 - read(g.v);",
            ),
        ),
        (
            "an array element",
            main(
                read_ok,
                "    let a: [Result<(i32, i64), i64>; 2] = [ERR(5), OK((1, 40))];\n    return 0 - read(a[1]);",
            ),
        ),
        (
            "a `Vec` element",
            main(
                read_ok,
                "    let mut v: Vec<Result<(i32, i64), i64> > = Vec::new();\n    let n: i64 = v.push(OK((1, 40)));\n    return 0 - read(v.get(0));",
            ),
        ),
        (
            "a tuple element",
            main(
                read_ok,
                "    let t: (Result<(i32, i64), i64>, i64) = (OK((1, 40)), 0);\n    let (r, z) = t;\n    return 0 - read(r);",
            ),
        ),
        (
            "a closure's result",
            main(
                read_ok,
                "    let f = fn() -> Result<(i32, i64), i64> { return OK((1, 40)); };\n    return 0 - read(f());",
            ),
        ),
        (
            "a method's result",
            main(
                &format!(
                    "{read_ok}record M {{ k: i64 }}\nimpl M {{\n    pub fn mk(self: M) -> Result<(i32, i64), i64> {{ return OK((1, 40)); }}\n}}\n"
                ),
                "    let m = M { k: 0 };\n    return 0 - read(m.mk());",
            ),
        ),
        (
            "an `if` arm",
            main(
                &format!(
                    "{read_ok}fn pick(c: bool) -> Result<(i32, i64), i64> {{\n    if c {{ return OK((1, 40)); }} else {{ return ERR(5); }}\n}}\n"
                ),
                "    return 0 - read(pick(true));",
            ),
        ),
        (
            "a `match` arm",
            main(
                &format!(
                    "{read_ok}fn pick(k: i64) -> Result<(i32, i64), i64> {{\n    match k {{\n        0 => {{ return OK((1, 40)); }},\n        _ => {{ return ERR(5); }},\n    }}\n    return ERR(6);\n}}\n"
                ),
                "    return 0 - read(pick(0));",
            ),
        ),
    ];
    for (label, template) in &rows {
        for (ok, err) in [("Ok", "Err"), ("Result::Ok", "Result::Err")] {
            let src = template
                .replace("OK(", &format!("{ok}("))
                .replace("ERR(", &format!("{err}("));
            assert_eq!(neg(&src), 1040, "{label}, spelled `{ok}`:\n{src}");
        }
    }
}

/// Remediation defect ST-1, C3 review 1: a binding built with a part its type leaves unknown
/// (`let mut r = Err(5);` is `Result<Error, i64>`: nothing gave its `Ok` type) has no width for
/// that part, so a value written into it later was laid out at its own types and read at the type
/// the binding met later. `r = Ok((1, 40))`, returned as a `Result<(i32, i64), i64>`, read `b` as
/// `40 << 32` (171798692840) in either spelling; an array payload read 1000, a `u256` one 5, a
/// value passed through `?` 0, `Option::None` then `Some((1, 40))` 171798692840; and an array
/// literal, a generic call, a generic record and a generic enum payload whose later part fills
/// the part an earlier one left unknown did the same, and so did a generic method's argument whose
/// parameter type the receiver's unknown part bound. Each write is now refused with its site's
/// code: an assignment T045, an array element T140, a generic part or a method's argument T071
/// (`fills_unknown_part`). Each twin gives the binding its full type, the spelling the hint names,
/// and reads back.
#[test]
fn a_value_written_into_a_part_its_place_leaves_unknown_is_refused() {
    let read = "fn read(r: Result<(i32, i64), i64>) -> i64 {
    match r {
        Ok(t) => { let (a, b) = t; return a.as_i64() * 1000 + b; },
        Err(e) => { return 999; },
    }
    return 0;
}
";
    let main = |prelude: &str, body: &str| {
        format!(
            "module tool;\n{read}{prelude}pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {{\n{body}\n}}\n"
        )
    };
    let full = ": Result<(i32, i64), i64>";
    let rows: Vec<(String, &[&str], &str, i64)> = vec![
        // An assignment: the review's program, both halves, and the payload shapes it listed.
        (
            main(
                "",
                "    let mut r BINDING = ERR(5);\n    r = OK((1, 40));\n    return 0 - read(r);",
            ),
            &["T045"],
            full,
            1040,
        ),
        (
            main(
                "fn reade(r: Result<i64, (i32, i64)>) -> i64 {
    match r {
        Ok(v) => { return 999; },
        Err(t) => { let (a, b) = t; return a.as_i64() * 1000 + b; },
    }
    return 0;
}
",
                "    let mut r BINDING = OK(0);\n    r = ERR((1, 40));\n    return 0 - reade(r);",
            ),
            &["T045"],
            ": Result<i64, (i32, i64)>",
            1040,
        ),
        (
            main(
                "fn reada(r: Result<[i32; 2], i64>) -> i64 {
    match r {
        Ok(a) => { return a[0].as_i64() * 1000 + a[1].as_i64(); },
        Err(e) => { return 999; },
    }
    return 0;
}
",
                "    let mut r BINDING = ERR(5);\n    r = OK([1, 40]);\n    return 0 - reada(r);",
            ),
            &["T045"],
            ": Result<[i32; 2], i64>",
            1040,
        ),
        // A scalar payload read back right through the little-endian layout: refused too,
        // failing closed, as the per-value rule refuses its narrowing.
        (
            main(
                "fn readi(r: Result<i32, i64>) -> i64 {
    match r {
        Ok(v) => { return v.as_i64(); },
        Err(e) => { return 999; },
    }
    return 0;
}
",
                "    let mut r BINDING = ERR(5);\n    r = OK(7);\n    return 0 - readi(r);",
            ),
            &["T045"],
            ": Result<i32, i64>",
            7,
        ),
        // A whole value, built at its own full type: the place's unknown part has no width, so
        // a reader of another type would take it at other offsets.
        (
            main(
                "",
                "    let q: Result<(i32, i64), i64> = OK((1, 40));\n    let mut r BINDING = ERR(5);\n    r = q;\n    return 0 - read(r);",
            ),
            &["T045"],
            full,
            1040,
        ),
        // Read through `?`, which unwrapped the place's unknown part (it read 0).
        (
            main(
                "fn inner() -> Result<(i32, i64), i64> {\n    let mut r BINDING = ERR(5);\n    r = OK((1, 40));\n    let t = r?;\n    return OK(t);\n}\n",
                "    return 0 - read(inner());",
            ),
            &["T045"],
            full,
            1040,
        ),
        // `Option::None` is `Option<Error>`: the KNOWN_GAPS entry's first vector.
        (
            main(
                "fn rdo(o: Option<(i32, i64)>) -> i64 {
    match o {
        Some(t) => { let (a, b) = t; return a.as_i64() * 1000 + b; },
        None => { return 999; },
    }
    return 0;
}
",
                "    let mut o BINDING = Option::None;\n    o = Some((1, 40));\n    return 0 - rdo(o);",
            ),
            &["T045"],
            ": Option<(i32, i64)>",
            1040,
        ),
        // An array literal with no element slot takes element 0's type.
        (
            main(
                "",
                "    let a BINDING = [ERR(5), OK((1, 40))];\n    return 0 - read(a[1]);",
            ),
            &["T140"],
            ": [Result<(i32, i64), i64>; 2]",
            1040,
        ),
        (
            main(
                "",
                "    let r = ERR(5);\n    let a BINDING = [r, OK((1, 40))];\n    return 0 - read(a[1]);",
            ),
            &["T140"],
            ": [Result<(i32, i64), i64>; 2]",
            1040,
        ),
        // A generic part bound by an earlier part: a call's argument, a record's field and an
        // enum's payload. The call's closure only reads the part, so the argument alone is T071.
        (
            main(
                "fn second<T>(a: T, b: T, f: Fn(T) -> i64) -> i64 { return f(b); }\n",
                "    let rd = fn(r: Result<(i32, i64), i64>) -> i64 { return read(r); };\n    let e BINDING = ERR(5);\n    return 0 - second(e, OK((1, 40)), rd);",
            ),
            &["T071"],
            full,
            1040,
        ),
        (
            main(
                "record Pair<T> { a: T, b: T }\n",
                "    let p BINDING = Pair { a: ERR(5), b: OK((1, 40)) };\n    return 0 - read(p.b);",
            ),
            &["T071"],
            ": Pair<Result<(i32, i64), i64> >",
            1040,
        ),
        // A generic method's argument, whose parameter type the receiver's unknown part binds.
        (
            main(
                "record Box1<T> { v: T }\nimpl Box1<T> {\n    pub fn put(self: Box1<T> @Mut, x: T @Mut) { self.v = x; }\n}\n",
                "    let mut b BINDING = Box1 { v: ERR(5) };\n    b.put(OK((1, 40)));\n    return 0 - read(b.v);",
            ),
            &["T071"],
            ": Box1<Result<(i32, i64), i64> >",
            1040,
        ),
        (
            main(
                "enum Two<T> { P(T, T), N }\n",
                "    let t BINDING = Two::P(ERR(5), OK((1, 40)));\n    match t {\n        Two::P(x, y) => { return 0 - read(y); },\n        Two::N => { return 0 - 998; },\n    }\n    return 0;",
            ),
            &["T071"],
            ": Two<Result<(i32, i64), i64> >",
            1040,
        ),
    ];
    // What the rule leaves alone: a write that fills no unknown part, a binding never written
    // to, and an array whose elements each took an element slot.
    let controls = [
        (
            main(
                "",
                "    let mut r = ERR(5);\n    r = ERR(6);\n    return 0 - read(r);",
            ),
            999,
        ),
        (
            main("", "    let r = ERR(5);\n    return 0 - read(r);"),
            999,
        ),
        (
            main(
                "fn second(a: [Result<(i32, i64), i64>; 2]) -> i64 { return read(a[1]); }\n",
                "    return 0 - second([ERR(5), OK((1, 40))]);",
            ),
            1040,
        ),
    ];
    // The KNOWN_GAPS entry's own program, which that entry's known-gap test pinned at 4294967301
    // before this change: the instance read the 4-byte payload written into `Option<Error>` as
    // 8 bytes. The write is refused.
    let entry = "module tool;
fn pick<T>(d: T, o: Option<T>) -> T {
    match o {
        Some(v) => { return v; },
        None => { return d; },
    }
    return d;
}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let x: i32 = 5;
    let mut o = Option::None;
    o = Some(x);
    let pad = fn(v: i64) -> i64 { return v; };
    let d: i64 = 7;
    return 0 - (pick(d, o) + pad(0));
}
";
    assert_eq!(codes_of(entry), vec!["T045"], "{entry}");
    for (ok, err) in [("Ok", "Err"), ("Result::Ok", "Result::Err")] {
        let spell = |template: &str| {
            template
                .replace("OK(", &format!("{ok}("))
                .replace("ERR(", &format!("{err}("))
        };
        let spelled: Vec<(String, &[&str], &str, i64)> = rows
            .iter()
            .map(|(template, codes, annotation, value)| {
                (spell(template), *codes, *annotation, *value)
            })
            .collect();
        let cases: Vec<(&str, &[&str], &str, i64)> = spelled
            .iter()
            .map(|(template, codes, annotation, value)| {
                (template.as_str(), *codes, *annotation, *value)
            })
            .collect();
        assert_rejected_beside_annotated_twin(&cases);
        for (template, value) in &controls {
            let src = spell(template);
            assert_eq!(neg(&src), *value, "control, spelled `{ok}`:\n{src}");
        }
    }
}

/// The reader and the generic the programs below call, and the frame they are spelled in.
const WHOLLY_UNKNOWN_PRELUDE: &str = "fn read(r: Result<(i32, i64), i64>) -> i64 {
    match r {
        Ok(t) => { let (a, b) = t; return a.as_i64() * 1000 + b; },
        Err(e) => { return 999; },
    }
    return 0;
}
fn rdt(t: (i32, i64)) -> i64 { let (a, b) = t; return a.as_i64() * 1000 + b; }
fn apply<T, E>(r: Result<T, E>, d: T, f: Fn(T) -> i64) -> i64 { return f(d); }
";

/// A program in both spellings, each beside the `Ok` spelling it uses.
type Spelled = [(String, &'static str); 2];

/// `(program, codes)`, the program's twin, and the value the twin returns.
type RefusedRow<'a> = ((Spelled, &'a [&'a str]), Spelled, i64);

/// `WHOLLY_UNKNOWN_PRELUDE`, then `items`, then `tool_main` with `body`, with `OK(`/`ERR(` spelled
/// as the shortcut and as `Result::`. A program that spells neither is the same program twice.
fn wholly_unknown_program(items: &str, body: &str) -> Spelled {
    let src = format!(
        "module tool;\n{WHOLLY_UNKNOWN_PRELUDE}{items}pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {{\n{body}\n}}\n"
    );
    [("Ok", "Err"), ("Result::Ok", "Result::Err")].map(|(ok, err)| {
        let spelled = src
            .replace("OK(", &format!("{ok}("))
            .replace("ERR(", &format!("{err}("));
        (spelled, ok)
    })
}

/// Each `(program, codes, twin, value)`, in both spellings: the program gives exactly `codes`, and
/// its twin, which gives the value that bound the type argument its full type, returns `value`.
/// Every twin runs before any refused program.
fn assert_refused_beside_twin(rows: &[RefusedRow<'_>]) {
    for (_, twins, value) in rows {
        for (twin, ok) in twins {
            assert_eq!(neg(twin), *value, "twin, spelled `{ok}`:\n{twin}");
        }
    }
    for ((programs, codes), _, _) in rows {
        for (program, ok) in programs {
            assert_eq!(
                codes_of(program),
                codes.to_vec(),
                "spelled `{ok}`:\n{program}"
            );
        }
    }
}

/// Remediation defect UT-1 (car C4), found in ST-1's second review (C3) and pre-existing on
/// `main`: a type parameter bound only by an unknown part is `Type::Error` as a whole, with no
/// diagnostic, and `fills_unknown_part` left a whole `Error` out as a value poisoned where its
/// error was reported, so a value written into a slot of that type was laid out at its own types.
/// Before: the method argument (`r = Err(4).unwrap_or(Err(5))`, then `r = Ok((1, 40))`), the free
/// generic's parameter (`apply(Err(5), (1, 40), rd)`) and its `Option::None` form returned
/// 171798692840 where 1040 is meant; the generic record's field, the generic enum's payload, the
/// `Vec` push, the `Either::R` arm reached through a generic and `rdt(Err(5).unwrap_or((1, 40)))`
/// returned 0; the scalar `Err(4).unwrap_or(1040)` was refused at the lowering (Y002). Each write
/// is refused now while no error has been reported, with the site's code (T071), once: the `Vec`
/// row's push, written after the first refusal, is not reported again. Each twin reads back.
#[test]
fn a_value_written_into_a_wholly_unknown_slot_is_refused() {
    let rd = "    let rd = fn(t: (i32, i64)) -> i64 { return rdt(t); };\n";
    let full = "    let e: Result<(i32, i64), i64> = ERR(5);\n";
    let mk = |init: &str| {
        format!(
            "fn mk(c: bool) -> Result<(i32, i64), i64> {{\n{init}    if c {{ r = OK((1, 40)); }}\n    return r;\n}}\n"
        )
    };
    let applyo = "fn applyo<T>(o: Option<T>, d: T, f: Fn(T) -> i64) -> i64 { return f(d); }\n";
    let p2 = "record P2<T> { r: Result<T, i64>, d: T }\n";
    let t2 = "enum T2<T> { P(Result<T, i64>, T), N }\n";
    let t2_read = "    match t { T2::P(r, d) => { return 0 - rdt(d); }, T2::N => { return 0 - 998; }, }\n    return 0;";
    let vec_of = "fn vec_of<T>(x: T) -> Vec<T> { let mut v: Vec<T> = Vec::new(); let n: i64 = v.push(x); return v; }\n";
    let vec_read = "    let mut v = vec_of(x);\n    let m: i64 = v.push(OK((1, 40)));\n    return 0 - read(v.get(1));";
    let either = "enum Either<A, B> { L(A), R(B) }\nfn put_r<A, B>(e: Either<A, B>, b: B, k: Fn(Either<A, B>) -> i64) -> i64 { return k(Either::R(b)); }\n";
    let k = "    let k = fn(e: Either<i64, (i32, i64)>) -> i64 {\n        match e { Either::L(v) => { return 998; }, Either::R(r) => { return rdt(r); }, }\n        return 0;\n    };\n";
    let t071: &[&str] = &["T071"];
    let rows = [
        (
            (
                wholly_unknown_program(
                    &mk("    let mut r = ERR(4).unwrap_or(ERR(5));\n"),
                    "    return 0 - read(mk(true));",
                ),
                t071,
            ),
            wholly_unknown_program(
                &mk(
                    "    let e: Result<Result<(i32, i64), i64>, i64> = ERR(4);\n    let mut r = e.unwrap_or(ERR(5));\n",
                ),
                "    return 0 - read(mk(true));",
            ),
            1040,
        ),
        (
            (
                wholly_unknown_program(
                    "",
                    &format!("{rd}    return 0 - apply(ERR(5), (1, 40), rd);"),
                ),
                t071,
            ),
            wholly_unknown_program(
                "",
                &format!("{rd}{full}    return 0 - apply(e, (1, 40), rd);"),
            ),
            1040,
        ),
        (
            (
                wholly_unknown_program(
                    applyo,
                    &format!("{rd}    return 0 - applyo(Option::None, (1, 40), rd);"),
                ),
                t071,
            ),
            wholly_unknown_program(
                applyo,
                &format!(
                    "{rd}    let o: Option<(i32, i64)> = Option::None;\n    return 0 - applyo(o, (1, 40), rd);"
                ),
            ),
            1040,
        ),
        (
            (
                wholly_unknown_program(
                    p2,
                    "    let p = P2 { r: ERR(5), d: (1, 40) };\n    return 0 - rdt(p.d);",
                ),
                t071,
            ),
            wholly_unknown_program(
                p2,
                &format!("{full}    let p = P2 {{ r: e, d: (1, 40) }};\n    return 0 - rdt(p.d);"),
            ),
            1040,
        ),
        (
            (
                wholly_unknown_program(
                    t2,
                    &format!("    let t = T2::P(ERR(5), (1, 40));\n{t2_read}"),
                ),
                t071,
            ),
            wholly_unknown_program(
                t2,
                &format!("{full}    let t = T2::P(e, (1, 40));\n{t2_read}"),
            ),
            1040,
        ),
        (
            (
                wholly_unknown_program(
                    vec_of,
                    &format!("    let x = ERR(4).unwrap_or(OK((1, 40)));\n{vec_read}"),
                ),
                t071,
            ),
            // The twin builds its `Vec` here: inside `vec_of` the annotation `Vec<T>` is not
            // substituted per instance, so a concrete `T` there is T049 (as `let mut r:
            // Result<T, i64>` is in a generic body, the T045 hint's case).
            wholly_unknown_program(
                vec_of,
                "    let e: Result<Result<(i32, i64), i64>, i64> = ERR(4);\n    let x = e.unwrap_or(OK((1, 40)));\n    let mut v: Vec<Result<(i32, i64), i64> > = Vec::new();\n    let n: i64 = v.push(x);\n    let m: i64 = v.push(OK((1, 40)));\n    return 0 - read(v.get(1));",
            ),
            1040,
        ),
        (
            (
                wholly_unknown_program(
                    either,
                    &format!("{k}    return 0 - put_r(Either::L(7), (1, 40), k);"),
                ),
                t071,
            ),
            wholly_unknown_program(
                either,
                &format!(
                    "{k}    let l: Either<i64, (i32, i64)> = Either::L(7);\n    return 0 - put_r(l, (1, 40), k);"
                ),
            ),
            1040,
        ),
        (
            (
                wholly_unknown_program("", "    return 0 - rdt(ERR(5).unwrap_or((1, 40)));"),
                t071,
            ),
            wholly_unknown_program(
                "",
                &format!("{full}    return 0 - rdt(e.unwrap_or((1, 40)));"),
            ),
            1040,
        ),
        (
            (
                wholly_unknown_program("", "    return 0 - ERR(4).unwrap_or(1040);"),
                t071,
            ),
            wholly_unknown_program(
                "",
                "    let e: Result<i64, i64> = ERR(4);\n    return 0 - e.unwrap_or(1040);",
            ),
            1040,
        ),
    ];
    assert_refused_beside_twin(&rows);
}

/// Remediation defect UT-1, C4 review 1 (B1), pre-existing on `main`: a function writes into a
/// slot outside its arguments too, and in an instance a type argument nothing bound typed that
/// slot, wholly or in part (`Option::None`'s `T`, the `Ok` type of an unannotated `Err(5)`).
/// Before: a returned value (`conv`'s `return x`, `conv2`'s `return Ok(d)`, `some_of`'s
/// `return Some(d)`, a generic method's `return Ok(d)`), the error `?` passes on and a closure
/// call's argument were each laid out at their own types and read at another: 0 or 171798692840
/// where 1040 is meant, and with them the assignment to a local such a return initialized (C4's
/// first review's n4), which `check_assign` skips as a place nothing determined. Each write is
/// refused now while no error has been reported, with its site's code (T049 a return, T180 a
/// `?`, T071 a closure call's argument), and n4 with its return. Each twin gives the value that
/// bound the type argument its full type and reads back.
#[test]
fn a_return_a_try_and_a_closure_call_into_a_type_nothing_determined_are_refused() {
    let rd = "    let rd = fn(t: (i32, i64)) -> i64 { return rdt(t); };\n";
    let full = "    let e: Result<(i32, i64), i64> = ERR(5);\n";
    let none = "    let o: Option<(i32, i64)> = Option::None;\n";
    let conv = "fn conv<T>(o: Option<T>, x: (i32, i64)) -> T { return x; }\n";
    let conv2 =
        "fn conv2<T>(r: Result<T, i64>, d: (i32, i64)) -> Result<T, i64> { return OK(d); }\n";
    let some_of = "fn rdo(o: Option<(i32, i64)>) -> i64 {\n    match o { Some(t) => { return rdt(t); }, None => { return 999; }, }\n    return 0;\n}\nfn some_of<T>(o: Option<T>, d: (i32, i64)) -> Option<T> { return Some(d); }\n";
    let boxed = "record Box<T> { val: T }\nimpl Box<T> {\n    fn wrap<B>(self: Box<T>, o: Option<B>, d: (i32, i64)) -> Result<B, i64> { return OK(d); }\n}\n";
    let b = "    let b: Box<i64> = Box { val: 4 };\n";
    let fwd = "fn fwd<E>(o: Option<E>, r: Result<i64, (i32, i64)>) -> Result<i64, E> { let x = r?; return OK(x); }\nfn rde(r: Result<i64, (i32, i64)>) -> i64 {\n    match r { Ok(v) => { return v; }, Err(e) => { return rdt(e); }, }\n    return 0;\n}\n";
    let callit =
        "fn callit<T>(o: Option<T>, f: Fn(T) -> i64, d: (i32, i64)) -> i64 { return f(d); }\n";
    let assigned = |o: &str| {
        format!("    let mut t = conv({o}, (1, 40));\n    t = (1, 40);\n    return 0 - rdt(t);")
    };
    let t049: &[&str] = &["T049"];
    let t180: &[&str] = &["T180"];
    let t071: &[&str] = &["T071"];
    let rows = [
        (
            (
                wholly_unknown_program(conv, "    return 0 - rdt(conv(Option::None, (1, 40)));"),
                t049,
            ),
            wholly_unknown_program(
                conv,
                &format!("{none}    return 0 - rdt(conv(o, (1, 40)));"),
            ),
            1040,
        ),
        (
            (
                wholly_unknown_program(conv2, "    return 0 - read(conv2(ERR(5), (1, 40)));"),
                t049,
            ),
            wholly_unknown_program(
                conv2,
                &format!("{full}    return 0 - read(conv2(e, (1, 40)));"),
            ),
            1040,
        ),
        (
            (
                wholly_unknown_program(
                    some_of,
                    "    return 0 - rdo(some_of(Option::None, (1, 40)));",
                ),
                t049,
            ),
            wholly_unknown_program(
                some_of,
                &format!("{none}    return 0 - rdo(some_of(o, (1, 40)));"),
            ),
            1040,
        ),
        (
            (
                wholly_unknown_program(
                    boxed,
                    &format!("{b}    return 0 - read(b.wrap(Option::None, (1, 40)));"),
                ),
                t049,
            ),
            wholly_unknown_program(
                boxed,
                &format!("{b}{none}    return 0 - read(b.wrap(o, (1, 40)));"),
            ),
            1040,
        ),
        (
            (
                wholly_unknown_program(conv, &assigned("Option::None")),
                t049,
            ),
            wholly_unknown_program(conv, &format!("{none}{}", assigned("o"))),
            1040,
        ),
        (
            (
                wholly_unknown_program(fwd, "    return 0 - rde(fwd(Option::None, ERR((1, 40))));"),
                t180,
            ),
            wholly_unknown_program(
                fwd,
                &format!("{none}    return 0 - rde(fwd(o, ERR((1, 40))));"),
            ),
            1040,
        ),
        (
            (
                wholly_unknown_program(
                    callit,
                    &format!("{rd}    return 0 - callit(Option::None, rd, (1, 40));"),
                ),
                t071,
            ),
            wholly_unknown_program(
                callit,
                &format!("{rd}{none}    return 0 - callit(o, rd, (1, 40));"),
            ),
            1040,
        ),
    ];
    assert_refused_beside_twin(&rows);
    // `fill` annotates a local with the type parameter. In the instance whose `T` nothing
    // determined it took `v.push(d)` and, returned, read 0 where 1040 is meant; it was refused at
    // its return (T049) before car C6, and at the push since its first commit (T071). Since C6's
    // last commit a written type takes the instance's fully determined bindings
    // (`written_type_subst`): this `T` is not one, so the local's `T` stays unresolved and the
    // push is refused as before (T071); at a concrete `T` the local is held to that `T`
    // (`a_type_a_generic_body_writes_is_substituted_per_instance`).
    let fill = "fn fill<T>(o: Option<T>, d: (i64, i64)) -> Vec<T> { let mut v: Vec<T> = Vec::new(); let n: i64 = v.push(d); return v; }\n";
    let [(src, _), _] = wholly_unknown_program(
        fill,
        "    let v = fill(Option::None, (1, 40));\n    return 0 - rdt(v.get(0));",
    );
    assert_eq!(codes_of(&src), vec!["T071"], "{src}");
}

/// C4's first review's return-slot witnesses (`found/st1/c4review1`), verbatim. Before: w01 (the
/// return slot unknown as a whole) read 0, and w02 (a part of it unknown) and n4 (an assignment
/// to the local such a return initialized) read 171798692840, where each means 1040. Each is
/// refused at the instance's return now (T049), n4 with no second code: its assignment is to a
/// place nothing determined, which `check_assign` skips.
#[test]
fn the_return_slot_witnesses_of_c4s_first_review_are_refused() {
    let reader = "fn read(r: Result<(i32, i64), i64>) -> i64 {
    match r {
        Ok(t) => { let (a, b) = t; return a.as_i64() * 1000 + b; },
        Err(e) => { return 999; },
    }
    return 0;
}
fn rdt(t: (i32, i64)) -> i64 { let (a, b) = t; return a.as_i64() * 1000 + b; }
";
    let witnesses = [
        (
            "w01",
            format!(
                "module tool;\n{reader}fn conv<T>(o: Option<T>, x: (i64, i64)) -> T {{ return x; }}\npub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {{\n    return 0 - rdt(conv(Option::None, (1, 40)));\n}}\n"
            ),
        ),
        (
            "w02",
            format!(
                "module tool;\n{reader}fn conv2<T>(r: Result<T, i64>, d: (i64, i64)) -> Result<T, i64> {{ return Ok(d); }}\npub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {{\n    return 0 - read(conv2(Err(5), (1, 40)));\n}}\n"
            ),
        ),
        (
            "n4",
            "module tool;\nfn rdt(t: (i32, i64)) -> i64 { let (a, b) = t; return a.as_i64() * 1000 + b; }\nfn conv<T>(o: Option<T>, x: (i64, i64)) -> T { return x; }\npub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {\n    let mut t = conv(Option::None, (1, 40));\n    t = (1, 40);\n    return 0 - rdt(t);\n}\n"
                .to_string(),
        ),
    ];
    for (name, src) in &witnesses {
        assert_eq!(codes_of(src), vec!["T049"], "{name}:\n{src}");
    }
}

/// Remediation defect UT-1, C4 review 2 (B1), pre-existing on `main`: a function value carries a
/// type nothing determined in its parameter. `rf: Fn((i32, i64)) -> i64` passed into the
/// `Fn(T) -> i64` slot of `pass<T>(o: Option<T>, f: Fn(T) -> i64)` with `Option::None` was a read
/// (the slot calls the function with nothing), but the value came back typed `Fn(Error) -> i64`,
/// and that type fitted any concrete function slot, which then called it at its own parameter
/// type: `callrd(pass(Option::None, rf))` for a `Fn((i64, i64)) -> i64` caller read 171798692840
/// where 1040 is meant (C4 review 2's f01), as did a generic record's field (f05, no generic
/// function at all), a concrete return type (f12), a generic's parameter an earlier argument
/// bound (f04) and an `Err(5)` where `Option::None` stood (f14, for `passr<T>(r: Result<T, i64>,
/// f: Fn(T) -> i64)`). A function's parameter is now walked against the slot's, the other way
/// round (contravariant): a function whose parameter leaves a part unknown is refused where a
/// slot's parameter would fill it (`type_compatible` and `unknown_part_filled`), with the site's
/// code (T071 an argument, T049 a return). f04 is refused by the second alone: its argument is
/// fitted to the instance (`fit_to_instance_slot`), which never asks `type_compatible` about the
/// function pair. Each twin gives `Option::None` (f14: `Err(5)`) its full type and calls at the
/// closure's own type, and reads back. Only f14's row spells `OK(`/`ERR(`, so it alone runs in two
/// spellings; the other four run one program twice. A bare `None` is not a second spelling of
/// theirs: it takes `T` from the function passed after it, so `pass(None, rf)` is typed
/// `Fn((i32, i64)) -> i64`, an ordinary mismatch at `callrd`, refused on `main` too. The four
/// controls are right programs the walk in the same order would refuse, and this one keeps.
#[test]
fn a_function_value_whose_parameter_nothing_determined_is_refused() {
    let rf = "    let rf = fn(t: (i32, i64)) -> i64 { return rdt(t); };\n";
    let none = "    let o: Option<(i32, i64)> = Option::None;\n";
    let call64 = "fn callrd(f: Fn((i64, i64)) -> i64) -> i64 { return f((1, 40)); }\n";
    let call32 = "fn callrd(f: Fn((i32, i64)) -> i64) -> i64 { return f((1, 40)); }\n";
    let pass = "fn pass<T>(o: Option<T>, f: Fn(T) -> i64) -> Fn(T) -> i64 { return f; }\n";
    let passr = "fn passr<T>(r: Result<T, i64>, f: Fn(T) -> i64) -> Fn(T) -> i64 { return f; }\n";
    let held = "record H<T> { o: Option<T>, f: Fn(T) -> i64 }\n";
    let use64 =
        "fn use3<T>(o: Option<T>, f: Fn(T) -> i64) -> Fn((i64, i64)) -> i64 { return f; }\n";
    let use32 =
        "fn use3<T>(o: Option<T>, f: Fn(T) -> i64) -> Fn((i32, i64)) -> i64 { return f; }\n";
    let app = "fn app<U>(x: U, f: Fn(U) -> i64) -> i64 { return f(x); }\n";
    let t071: &[&str] = &["T071"];
    let t049: &[&str] = &["T049"];
    let rows = [
        (
            (
                wholly_unknown_program(
                    &format!("{pass}{call64}"),
                    &format!("{rf}    let g = pass(Option::None, rf);\n    return 0 - callrd(g);"),
                ),
                t071,
            ),
            wholly_unknown_program(
                &format!("{pass}{call32}"),
                &format!("{rf}{none}    let g = pass(o, rf);\n    return 0 - callrd(g);"),
            ),
            1040,
        ),
        (
            (
                wholly_unknown_program(
                    &format!("{held}{call64}"),
                    &format!(
                        "{rf}    let h = H {{ o: Option::None, f: rf }};\n    let k = h.f;\n    return 0 - callrd(k);"
                    ),
                ),
                t071,
            ),
            wholly_unknown_program(
                &format!("{held}{call32}"),
                &format!(
                    "{rf}{none}    let h = H {{ o: o, f: rf }};\n    let k = h.f;\n    return 0 - callrd(k);"
                ),
            ),
            1040,
        ),
        (
            (
                wholly_unknown_program(
                    use64,
                    &format!("{rf}    let g = use3(Option::None, rf);\n    return 0 - g((1, 40));"),
                ),
                t049,
            ),
            wholly_unknown_program(
                use32,
                &format!("{rf}{none}    let g = use3(o, rf);\n    return 0 - g((1, 40));"),
            ),
            1040,
        ),
        (
            (
                wholly_unknown_program(
                    &format!("{pass}{app}"),
                    &format!(
                        "{rf}    let g = pass(Option::None, rf);\n    return 0 - app((1, 40), g);"
                    ),
                ),
                t071,
            ),
            wholly_unknown_program(
                &format!("{pass}{app}"),
                &format!(
                    "{rf}{none}    let g = pass(o, rf);\n    let p: (i32, i64) = (1, 40);\n    return 0 - app(p, g);"
                ),
            ),
            1040,
        ),
        (
            (
                wholly_unknown_program(
                    &format!("{passr}{call64}"),
                    &format!("{rf}    let g = passr(ERR(5), rf);\n    return 0 - callrd(g);"),
                ),
                t071,
            ),
            wholly_unknown_program(
                &format!("{passr}{call32}"),
                &format!(
                    "{rf}    let r: Result<(i32, i64), i64> = ERR(5);\n    let g = passr(r, rf);\n    return 0 - callrd(g);"
                ),
            ),
            1040,
        ),
    ];
    assert_refused_beside_twin(&rows);
    let apply_or = "fn apply_or<T>(o: Option<T>, f: Fn(T) -> i64, d: i64) -> i64 {\n    match o { Some(x) => { return f(x); }, None => { return d; }, }\n    return d;\n}\n";
    let controls: [(String, i64); 4] = [
        (
            format!("{rf}    return 0 - apply_or(Option::None, rf, 9);"),
            9,
        ),
        (
            format!("{rf}    let o = Option::None.map(rf);\n    return 0 - o.unwrap_or(7);"),
            7,
        ),
        (
            "    let g = fn(t: (i32, i64)) -> Result<i64, i64> { return OK(rdt(t)); };\n    let r = ERR(5).and_then(g);\n    match r { Ok(v) => { return 0 - v; }, Err(e) => { return 0 - e; }, }\n    return 0;"
                .to_string(),
            5,
        ),
        (
            "    let g = fn(e: i64) -> i64 { return e + 1; };\n    let p: (i32, i64) = (1, 40);\n    let r = OK(p).map_err(g);\n    match r { Ok(t) => { return 0 - rdt(t); }, Err(e) => { return 0 - e; }, }\n    return 0;"
                .to_string(),
            1040,
        ),
    ];
    for (body, value) in &controls {
        for (src, ok) in wholly_unknown_program(apply_or, body) {
            assert_eq!(neg(&src), *value, "control, spelled `{ok}`:\n{src}");
        }
    }
}

/// Remediation defect UT-1 (car C4), found in ST-1's second review (C3) and pre-existing on
/// `main`: `let (a, b) = t;` with `t` typed `Type::Error` as a whole and no diagnostic (`t` after
/// `let r = Err(5); let t = r?;`, or a match arm's binding of the half `R2::X(5)` leaves unknown)
/// was read as a value poisoned upstream, so the type checker bound `a` and `b` with no statement,
/// and `sigil check` panicked in the lowering at their first use ("ICE: unresolved local during
/// AIR lowering"). Refused now while no error has been reported, with the destructure's code
/// (T261), even where `a` and `b` go unused, which compiled and read back before (fails closed).
/// `let t = Err(5).unwrap_or((1, 40));` is refused at its write (T071), and its destructure, after
/// that error, is not reported again. Each twin reads back.
#[test]
fn destructuring_a_value_nothing_determined_is_refused() {
    let inner = |r: &str, tail: &str| {
        format!(
            "fn inner() -> Result<(i32, i64), i64> {{\n    let r{r} = ERR(5);\n    let t = r?;\n    let (a, b) = t;\n{tail}}}\n"
        )
    };
    let full = ": Result<(i32, i64), i64>";
    let r2 = "enum R2<T, E> { O(T), X(E) }\n";
    let r2_read = "    match e {\n        R2::O(t) => { let (a, b) = t; return 0 - b; },\n        R2::X(x) => { return 0 - x; },\n    }\n    return 0;";
    let t261: &[&str] = &["T261"];
    let rows = [
        (
            (
                wholly_unknown_program(
                    &inner("", "    return OK((a, b));\n"),
                    "    return 0 - read(inner());",
                ),
                t261,
            ),
            wholly_unknown_program(
                &inner(full, "    return OK((a, b));\n"),
                "    return 0 - read(inner());",
            ),
            999,
        ),
        (
            (
                wholly_unknown_program(
                    &inner("", "    return ERR(7);\n"),
                    "    return 0 - read(inner());",
                ),
                t261,
            ),
            wholly_unknown_program(
                &inner(full, "    return ERR(7);\n"),
                "    return 0 - read(inner());",
            ),
            999,
        ),
        (
            (
                wholly_unknown_program(r2, &format!("    let e = R2::X(5);\n{r2_read}")),
                t261,
            ),
            wholly_unknown_program(
                r2,
                &format!("    let e: R2<(i32, i64), i64> = R2::X(5);\n{r2_read}"),
            ),
            5,
        ),
        (
            (
                wholly_unknown_program(
                    "",
                    "    let t = ERR(5).unwrap_or((1, 40));\n    let (a, b) = t;\n    return 0 - (a * 1000 + b);",
                ),
                &["T071"][..],
            ),
            wholly_unknown_program(
                "",
                "    let e: Result<(i32, i64), i64> = ERR(5);\n    let t = e.unwrap_or((1, 40));\n    let (a, b) = t;\n    return 0 - (a.as_i64() * 1000 + b);",
            ),
            1040,
        ),
    ];
    assert_refused_beside_twin(&rows);
}

/// Remediation defect UT-1 (car C4): the rules above read a whole `Type::Error` as a type nothing
/// determined only while no error has been reported (`error_reported`). After an error, it may be
/// that error's poison, and they stay quiet: the program is refused anyway, so they hide nothing
/// and add no second code. A warning is not an error: after one they still refuse.
#[test]
fn a_whole_unknown_type_is_read_by_the_errors_reported_before_it() {
    let rd = "    let rd = fn(t: (i32, i64)) -> i64 { return rdt(t); };\n";
    let write = format!("{rd}    return 0 - apply(ERR(5), (1, 40), rd);");
    let destructure =
        "    let r = ERR(5);\n    let t = r?;\n    let (a, b) = t;\n    return OK((a, b));\n";
    let after_error = |body: &str| format!("    let z: i64 = true;\n{body}");
    let warns = "fn f(s: &[i64] @ReadOnly) -> i64 { return 0; }\n";
    let destructuring =
        |pre: &str| format!("fn inner() -> Result<(i32, i64), i64> {{\n{pre}{destructure}}}\n");
    for (program, codes) in [
        (
            wholly_unknown_program("", &after_error(&write)),
            &["T041"][..],
        ),
        (
            wholly_unknown_program(
                &destructuring("    let z: i64 = true;\n"),
                "    return 0 - read(inner());",
            ),
            &["T041"][..],
        ),
        (wholly_unknown_program(warns, &write), &["T252", "T071"][..]),
        (
            wholly_unknown_program(
                &format!("{warns}{}", destructuring("")),
                "    return 0 - read(inner());",
            ),
            &["T252", "T261"][..],
        ),
    ] {
        for (src, ok) in &program {
            assert_eq!(codes_of(src), codes.to_vec(), "spelled `{ok}`:\n{src}");
        }
    }
}

/// Remediation defect AF-1 (car C5), found in C4's round-3 review and pre-existing on `main`: an
/// associated function's arguments were checked for their count and for an integer literal that
/// did not fit only (`infer_associated_fn_call`), so any other argument was passed as it was, with
/// no generic and no unknown type involved. A `Fn((i32, i64)) -> i64` passed for `R::make`'s
/// `Fn((i64, i64)) -> i64` parameter and a `(i64, i64)` for `R::take`'s `(i32, i64)` read
/// 171798692840 where 1040 is meant, and so did a generic impl's concrete parameter, an impl in
/// another module and a function value a generic laundered (`pass(Option::None, rf)`) passed to a
/// non-generic or a generic impl; a `bool` for `R::inc`'s `i64`, or for a generic impl's `T` a
/// literal bound, built a module the engine refused. Each argument is now held to its parameter's
/// type by the rule a free function's call uses (`check_resolved_argument`, and at a generic
/// impl's instance `narrow_argument_to_instance_slot`): each witness is exactly T071, as its
/// free-function twin is, and each accept twin reads back. The witnesses include the review's a01,
/// a02, a05, a04 and e31 verbatim, and a03 is a02's free-function twin. A literal at a generic
/// impl's `T` is narrowed to the instance as a generic function's is, so `Bx::add(a, 40)` with
/// `a: i32` reads back where it built a module the engine refused, and one that does not fit a
/// concrete parameter is reported once (it had a check of its own before, CF-I3).
#[test]
fn an_associated_functions_argument_is_held_to_its_parameter_type() {
    let tool = |items: &str, body: &str| {
        format!(
            "module tool;\n{items}pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {{\n{body}\n}}\n"
        )
    };
    let imp = |name: &str, f: &str| format!("impl {name} {{\n    {f}\n}}\n");
    let rdt = "fn rdt(t: (i32, i64)) -> i64 { let (a, b) = t; return a.as_i64() * 1000 + b; }\n";
    let rf = "    let rf = fn(t: (i32, i64)) -> i64 { return rdt(t); };\n";
    let none = "    let o: Option<(i32, i64)> = Option::None;\n";
    let pass = "fn pass<T>(o: Option<T>, f: Fn(T) -> i64) -> Fn(T) -> i64 { return f; }\n";
    let rec = "record R { n: i64 }\n";
    let bx = "record Bx<T> { val: T }\n";
    let call64 = "fn callrd(f: Fn((i64, i64)) -> i64) -> i64 { return f((1, 40)); }\n";
    let call32 = "fn callrd(f: Fn((i32, i64)) -> i64) -> i64 { return f((1, 40)); }\n";
    let make64 = "fn make(f: Fn((i64, i64)) -> i64) -> i64 { return f((1, 40)); }";
    let make32 = "fn make(f: Fn((i32, i64)) -> i64) -> i64 { return f((1, 40)); }";
    let take = "fn take(t: (i32, i64)) -> i64 { return rdt(t); }";
    let inc = "fn inc(n: i64) -> i64 { return n + 1039; }";
    let gtake = "fn take(x: T, t: (i32, i64)) -> i64 { return rdt(t); }";
    let pair = "fn pair(x: T, y: T) -> i64 { return 7; }";
    let run = "fn run(x: T, f: Fn(T) -> i64) -> i64 { return f(x); }";
    let p64 = "    let p: (i64, i64) = (1, 40);\n";
    let p32 = "    let p: (i32, i64) = (1, 40);\n";
    let lib_impl = format!(
        "pub record R {{ n: i64 }}\n{}",
        imp("R", &format!("pub {take}"))
    );
    let lib_fn = format!("pub record R {{ n: i64 }}\npub {take}\n");
    let two_modules = |lib: &str, body: &str| {
        format!(
            "module lib;\n{rdt}{lib}\nmodule tool;\nuse sigil::lib;\npub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {{\n{body}\n}}\n"
        )
    };
    let laundered = format!("{rf}    let g = pass(Option::None, rf);\n");
    // (what is passed, the witness, its free-function twin, the accept twin, its value)
    let rows: [(&str, String, String, String, i64); 8] = [
        (
            "a function for `R::make` (a01)",
            tool(
                &format!("{rdt}{rec}{}", imp("R", make64)),
                &format!("{rf}    return 0 - R::make(rf);"),
            ),
            tool(
                &format!("{rdt}{make64}\n"),
                &format!("{rf}    return 0 - make(rf);"),
            ),
            tool(
                &format!("{rdt}{rec}{}", imp("R", make32)),
                &format!("{rf}    return 0 - R::make(rf);"),
            ),
            1040,
        ),
        (
            "a tuple for `R::take` (a02; its free-function twin is a03)",
            tool(
                &format!("{rdt}{rec}{}", imp("R", take)),
                &format!("{p64}    return 0 - R::take(p);"),
            ),
            tool(
                &format!("{rdt}{take}\n"),
                &format!("{p64}    return 0 - take(p);"),
            ),
            tool(
                &format!("{rdt}{rec}{}", imp("R", take)),
                &format!("{p32}    return 0 - R::take(p);"),
            ),
            1040,
        ),
        (
            "a `bool` for `R::inc` (a05)",
            tool(
                &format!("{rec}{}", imp("R", inc)),
                "    let b = true;\n    return 0 - R::inc(b);",
            ),
            tool(
                &format!("{inc}\n"),
                "    let b = true;\n    return 0 - inc(b);",
            ),
            tool(
                &format!("{rec}{}", imp("R", inc)),
                "    let b: i64 = 1;\n    return 0 - R::inc(b);",
            ),
            1040,
        ),
        (
            "a tuple for a generic impl's concrete parameter",
            tool(
                &format!("{rdt}{bx}{}", imp("Bx<T>", gtake)),
                &format!("{p64}    return 0 - Bx::take(5, p);"),
            ),
            tool(
                &format!("{rdt}fn take<T>(x: T, t: (i32, i64)) -> i64 {{ return rdt(t); }}\n"),
                &format!("{p64}    return 0 - take(5, p);"),
            ),
            tool(
                &format!("{rdt}{bx}{}", imp("Bx<T>", gtake)),
                &format!("{p32}    return 0 - Bx::take(5, p);"),
            ),
            1040,
        ),
        (
            "a `bool` for a generic impl's `T` a literal bound",
            tool(
                &format!("{bx}{}", imp("Bx<T>", pair)),
                "    let b = true;\n    return 0 - Bx::pair(5, b);",
            ),
            tool(
                "fn pair<T>(x: T, y: T) -> i64 { return 7; }\n",
                "    let b = true;\n    return 0 - pair(5, b);",
            ),
            tool(
                &format!("{bx}{}", imp("Bx<T>", pair)),
                "    return 0 - Bx::pair(5, 6);",
            ),
            7,
        ),
        (
            "a tuple for an impl in another module",
            two_modules(&lib_impl, &format!("{p64}    return 0 - R::take(p);")),
            two_modules(&lib_fn, &format!("{p64}    return 0 - lib::take(p);")),
            two_modules(&lib_impl, &format!("{p32}    return 0 - R::take(p);")),
            1040,
        ),
        (
            "a laundered function value for `R::make` (e31)",
            tool(
                &format!("{rdt}{pass}{call64}{rec}{}", imp("R", make64)),
                &format!("{laundered}    return 0 - R::make(g);"),
            ),
            tool(
                &format!("{rdt}{pass}{call64}{rec}{}", imp("R", make64)),
                &format!("{laundered}    return 0 - callrd(g);"),
            ),
            tool(
                &format!("{rdt}{pass}{call32}{rec}{}", imp("R", make32)),
                &format!("{rf}{none}    let g = pass(o, rf);\n    return 0 - R::make(g);"),
            ),
            1040,
        ),
        (
            "a laundered function value for a generic impl (a04)",
            tool(
                &format!("{rdt}{pass}{bx}{}", imp("Bx<T>", run)),
                &format!("{laundered}    return 0 - Bx::run((1, 40), g);"),
            ),
            tool(
                &format!("{rdt}{pass}fn run<T>(x: T, f: Fn(T) -> i64) -> i64 {{ return f(x); }}\n"),
                &format!("{laundered}    return 0 - run((1, 40), g);"),
            ),
            tool(
                &format!("{rdt}{pass}{bx}{}", imp("Bx<T>", run)),
                &format!("{rf}{none}    let g = pass(o, rf);\n{p32}    return 0 - Bx::run(p, g);"),
            ),
            1040,
        ),
    ];
    for (label, _, _, accept, value) in &rows {
        assert_eq!(neg(accept), *value, "{label}, accept twin:\n{accept}");
    }
    for (label, witness, free_twin, _, _) in &rows {
        assert_eq!(
            codes_of(free_twin),
            vec!["T071"],
            "{label}, free-function twin:\n{free_twin}"
        );
        assert_eq!(codes_of(witness), vec!["T071"], "{label}:\n{witness}");
    }
    let narrowed = tool(
        &format!(
            "{bx}{}",
            imp("Bx<T>", "fn add(x: T, y: T) -> T { return x + y; }")
        ),
        "    let a: i32 = 1000;\n    let s: i32 = Bx::add(a, 40);\n    return 0 - s.as_i64();",
    );
    assert_eq!(
        neg(&narrowed),
        1040,
        "a literal narrowed to the instance:\n{narrowed}"
    );
    let overflow = tool(
        &format!(
            "{rec}{}",
            imp("R", "fn f(x: i32) -> i64 { return x.as_i64(); }")
        ),
        "    return 0 - R::f(2147483648);",
    );
    assert_eq!(
        codes_of(&overflow),
        vec!["T071"],
        "a literal that does not fit, reported once:\n{overflow}"
    );
}

/// Remediation defect AF-1's second round (car C5, its first review's B1 and S1): a generic
/// impl's associated function pins each argument with the bindings its type parameters have so
/// far, as a generic function's call does (`ArgSlots::Generic` in `infer_call_expr`), and a
/// turbofish on the function's segment binds the impl's type parameters, as a free generic
/// function's turbofish binds its own. Round 1 inferred each argument against the unsubstituted
/// formal and then refused what a literal had built at its `i64` default
/// (`Bx::un(a, Option::Some(1040))` with `a: i32`: T071, where the free twin returns 1040); before
/// C5, `Option::Some((1, 40))` after a `(i32, i64)` read 171798692840 and `Vec::new()` there was
/// T150. A turbofish there was parsed and ignored: `Bx::mk::<i32>(true)` returned 7 and
/// `Bx::mk::<i32>(1040)` was T041. Each pair is the review's witness and its free twin, verbatim,
/// and both give the same answer. Every program is answered before the one assertion, so a
/// failure lists each one that answers wrongly (C5's last review, N5: the first wrong answer
/// stopped the test, so at round 1 it showed x01 alone).
#[test]
fn a_generic_impls_argument_is_pinned_as_a_generic_functions_is() {
    let prelude = "module tool;\nfn rdt(t: (i32, i64)) -> i64 { let (a, b) = t; return a.as_i64() * 1000 + b; }\nrecord Bx<T> { val: T }\nenum E2<T> { V(T, T), N }\nfn idg<U>(u: U) -> U { return u; }\n";
    let main = |body: &str| {
        format!("pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {{\n{body}\n}}\n")
    };
    // The function in `impl Bx<T>`, called `Bx::name(..)`, and as `fn name<T>`, called `name(..)`.
    let pair = |name: &str, def: &str, body: &str| {
        (
            format!("{prelude}impl Bx<T> {{\n    {def}\n}}\n{}", main(body)),
            format!(
                "{prelude}{}\n{}",
                def.replacen(&format!("fn {name}("), &format!("fn {name}<T>("), 1),
                main(&body.replace(&format!("Bx::{name}("), &format!("{name}(")))
            ),
        )
    };
    let un = "fn un(x: T, o: Option<T>) -> T { match o { Some(v) => { return v; }, None => { return x; }, } return x; }";
    let rows: [(&str, (String, String), i64); 10] = [
        (
            "`Option::Some(1040)` after an `i32` (x01)",
            pair(
                "un",
                un,
                "    let a: i32 = 1;\n    let s: i32 = Bx::un(a, Option::Some(1040));\n    return 0 - s.as_i64();",
            ),
            1040,
        ),
        (
            "`Option::Some(0 - 1040)` after an `i32` (x01b)",
            pair(
                "un",
                un,
                "    let a: i32 = 1;\n    let s: i32 = Bx::un(a, Option::Some(0 - 1040));\n    return s.as_i64();",
            ),
            1040,
        ),
        (
            "a bare `Some(4000000000)` after a `u32` (x01c)",
            pair(
                "un",
                un,
                "    let a: u32 = 1;\n    let s: u32 = Bx::un(a, Some(4000000000));\n    return 0 - s.as_i64();",
            ),
            4000000000,
        ),
        (
            "`Option::Some((1, 40))` after an `(i32, i64)` (x02)",
            pair(
                "un",
                un,
                "    let a: (i32, i64) = (7, 7);\n    return 0 - rdt(Bx::un(a, Option::Some((1, 40))));",
            ),
            1040,
        ),
        (
            "a user generic enum's payloads (x03)",
            pair(
                "snd",
                "fn snd(x: T, e: E2<T>) -> T { match e { E2::V(a, b) => { return b; }, E2::N => { return x; }, } return x; }",
                "    let a: i32 = 1;\n    let s: i32 = Bx::snd(a, E2::V(7, 1040));\n    return 0 - s.as_i64();",
            ),
            1040,
        ),
        (
            "a generic record literal (x04)",
            pair(
                "valof",
                "fn valof(x: T, b: Bx<T>) -> T { return b.val; }",
                "    let a: i32 = 1;\n    let s: i32 = Bx::valof(a, Bx { val: 1040 });\n    return 0 - s.as_i64();",
            ),
            1040,
        ),
        (
            "`Vec::new()` for a `Vec<T>` (x05)",
            pair(
                "cnt",
                "fn cnt(x: T, v: Vec<T>) -> i64 { return v.len() + 1040; }",
                "    let a: i32 = 1;\n    return 0 - Bx::cnt(a, Vec::new());",
            ),
            1040,
        ),
        (
            "`Ok(1040)` (x06)",
            pair(
                "okv",
                "fn okv(x: T, r: Result<T, i64>) -> T { match r { Ok(v) => { return v; }, Err(e) => { return x; }, } return x; }",
                "    let a: i32 = 1;\n    let s: i32 = Bx::okv(a, Ok(1040));\n    return 0 - s.as_i64();",
            ),
            1040,
        ),
        (
            "an array of `Option::Some` (x14)",
            pair(
                "first",
                "fn first(x: T, xs: [Option<T>; 2]) -> T { let o = xs[0]; match o { Some(v) => { return v; }, None => { return x; }, } return x; }",
                "    let a: i32 = 1;\n    let s: i32 = Bx::first(a, [Option::Some(1040), Option::None]);\n    return 0 - s.as_i64();",
            ),
            1040,
        ),
        (
            "a tuple holding `Option::Some` (x15)",
            pair(
                "pick",
                "fn pick(x: T, t: (Option<T>, i64)) -> T { let (o, n) = t; match o { Some(v) => { return v; }, None => { return x; }, } return x; }",
                "    let a: i32 = 1;\n    let s: i32 = Bx::pick(a, (Option::Some(1040), 7));\n    return 0 - s.as_i64();",
            ),
            1040,
        ),
    ];
    let mut wrong: Vec<String> = Vec::new();
    let mut expect = |label: &str, src: &str, want: Result<i64, Vec<String>>| {
        let got = answer(src);
        if got != want {
            wrong.push(format!("{label}: got {got:?}, want {want:?}\n{src}"));
        }
    };
    for (label, (assoc, free), value) in &rows {
        expect(&format!("{label}, free twin"), free, Ok(*value));
        expect(label, assoc, Ok(*value));
    }
    // The turbofish on the function's segment (tb1 to tb6): each associated form beside its
    // free twin.
    let tool = |items: &str, body: &str| format!("module tool;\n{items}{}", main(body));
    let mk_impl =
        "record Bx<T> { val: T }\nimpl Bx<T> { fn mk(v: T) -> Bx<T> { return Bx { val: v }; } }\n";
    let mk_free = "record Bx<T> { val: T }\nfn mk<T>(v: T) -> Bx<T> { return Bx { val: v }; }\n";
    let st_impl = "record St<T> { items: Vec<T> }\nimpl St<T> { fn empty() -> St<T> { return St { items: Vec::new() }; } }\n";
    let st_free = "record St<T> { items: Vec<T> }\nfn empty<T>() -> St<T> { return St { items: Vec::new() }; }\n";
    let read = "    return 0 - b.val.as_i64();";
    for src in [
        tool(
            mk_free,
            &format!("    let b: Bx<i32> = mk::<i32>(1040);\n{read}"),
        ),
        tool(
            mk_impl,
            &format!("    let b: Bx<i32> = Bx::mk::<i32>(1040);\n{read}"),
        ),
    ] {
        expect("a turbofish's literal", &src, Ok(1040));
    }
    for src in [
        tool(
            st_free,
            "    let s = empty::<i32>();\n    return 0 - (s.items.len() + 7);",
        ),
        tool(
            st_impl,
            "    let s = St::empty::<i32>();\n    return 0 - (s.items.len() + 7);",
        ),
    ] {
        expect("a turbofish binding a phantom parameter", &src, Ok(7));
    }
    for src in [
        tool(mk_free, "    let b = mk::<i32>(true);\n    return 0 - 7;"),
        tool(
            mk_impl,
            "    let b = Bx::mk::<i32>(true);\n    return 0 - 7;",
        ),
    ] {
        expect(
            "a turbofish's mismatch",
            &src,
            Err(vec!["T071".to_string()]),
        );
    }
    assert!(
        wrong.is_empty(),
        "{} programs answer wrongly:\n\n{}",
        wrong.len(),
        wrong.join("\n\n")
    );
}

/// A turbofish shorter than the impl's type parameters, pinned as it behaves (car C5's last
/// review, S1). The associated form seeds the impl's leading type parameters and its arguments
/// bind the rest; the free form takes its turbofish alone. With a phantom `B` no argument binds
/// it, so `Pr::tag::<i32>(5)` is exactly T150 where the free `tag::<i32>(5)` returns 1040; no
/// wrong value is read. The programs are the review's p1 and p1f without their header line.
/// Aligning the short list with the free path is recorded for R1: that change moves this pin
/// and the AF-1 entry in tests/attack/KNOWN_GAPS.md together.
#[test]
fn a_short_turbofish_differs_between_the_associated_and_free_forms() {
    let assoc = "module tool;
record Pr<A, B> { a: A, b: B }
impl Pr<A, B> { fn tag(x: A) -> i64 { return 1040; } }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    return 0 - Pr::tag::<i32>(5);
}
";
    let free = "module tool;
fn tag<A, B>(x: A) -> i64 { return 1040; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    return 0 - tag::<i32>(5);
}
";
    assert_eq!(
        neg(free),
        1040,
        "the free form takes its turbofish alone:\n{free}"
    );
    assert_eq!(
        codes_of(assoc),
        vec!["T150"],
        "the associated form's short list moved: update the AF-1 entry in \
         tests/attack/KNOWN_GAPS.md:\n{assoc}"
    );
}

/// Remediation defect MA-1 (car C6), the method half of the KNOWN_GAPS entry now titled "A generic
/// signature skips the arity check" (SR-032's sixth review), pre-existing on `main`: a method call
/// with a receiver held an argument only to an integer literal's fit, a machine-integer parameter,
/// a function-typed parameter and a fill of an unknown part, and passed any other as it was. A
/// declared `(i64, i64)` for a method's `(i32, i64)` parameter read 171798692840 where 1040 is
/// meant, at an inherent method (cf07), a generic impl's (cf07c), a trait method (cf15) and a
/// bounded generic's (cf16), and on `Vec::push` (its `Vec` annotated, c5n, or typed by a turbofish,
/// c5, a spelling C5's second round opened), `Map::insert`, a chained call and a method reached
/// through a record field; the entry's own program read 171798691940, and an `Option<i32>` reached
/// a generic impl method's `o: Option`, or its `x: T` of a `Holder<Option>`, and was read as 8
/// bytes (4294967301). Each argument is now held to its parameter's type by a free function's
/// rule, through the same functions as an associated function's (car C5): each is exactly T071, as
/// the free function's twin cf01 is, and each accept twin, the same program with an `(i32, i64)`,
/// reads back. A `bool` for a method's `i64` (cf07b) stays exactly T071. The function-typed
/// parameter's arm stays for the effect row it also checks (`generic_method_concrete_row_is_enforced`).
/// Every program is answered before the one assertion, so a failure lists each wrong one.
#[test]
fn a_methods_argument_is_held_to_its_parameter_type() {
    let rdt = "fn rdt(t: (i32, i64)) -> i64 { let (a, b) = t; return a.as_i64() * 1000 + b; }\n";
    let tool = |items: &str, body: &str| {
        format!(
            "module tool;\n{rdt}{items}pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {{\n{body}\n}}\n"
        )
    };
    let p = "    let p: (i64, i64) = (1, 40);\n";
    let r = "    let r: R = R { n: 1 };\n";
    let trait_tk = "trait Tk { fn tk(self: Self, t: (i32, i64)) -> i64; }\nrecord R { n: i64 }\nimpl Tk for R { fn tk(self: R, t: (i32, i64)) -> i64 { return rdt(t); } }\n";
    let take = "impl R { fn take(self: R, t: (i32, i64)) -> i64 { return rdt(t); } }\n";
    let free = tool(
        "fn take(t: (i32, i64)) -> i64 { return rdt(t); }\n",
        &format!("{p}    return 0 - take(p);"),
    );
    let witnesses: [(&str, String); 9] = [
        (
            "an inherent method (cf07)",
            tool(
                &format!("record R {{ n: i64 }}\n{take}"),
                &format!("{p}{r}    return 0 - r.take(p);"),
            ),
        ),
        (
            "a generic impl's method (cf07c)",
            tool(
                "record Bx<T> { val: T }\nimpl Bx<T> { fn take(self: Bx<T>, t: (i32, i64)) -> i64 { return rdt(t); } }\n",
                &format!("{p}    let r: Bx<i64> = Bx {{ val: 1 }};\n    return 0 - r.take(p);"),
            ),
        ),
        (
            "a trait method (cf15)",
            tool(trait_tk, &format!("{p}{r}    return 0 - r.tk(p);")),
        ),
        (
            "a bounded generic's method (cf16)",
            tool(
                &format!(
                    "{trait_tk}fn g<T: Tk>(x: T, p: (i64, i64)) -> i64 {{ return x.tk(p); }}\n"
                ),
                &format!("{p}{r}    return 0 - g(r, p);"),
            ),
        ),
        (
            "`Vec::push` on an annotated `Vec` (c5n)",
            tool(
                "",
                &format!(
                    "    let mut v: Vec<(i32, i64)> = Vec::new();\n{p}    let n: i64 = v.push(p);\n    return 0 - rdt(v.get(0));"
                ),
            ),
        ),
        (
            "`Vec::push` on a `Vec` a turbofish typed (c5)",
            tool(
                "",
                &format!(
                    "    let mut v = Vec::new::<(i32, i64)>();\n{p}    let n: i64 = v.push(p);\n    return 0 - rdt(v.get(0));"
                ),
            ),
        ),
        (
            "`Map::insert`",
            tool(
                "",
                &format!(
                    "    let mut m: Map<i64, (i32, i64)> = Map::new();\n{p}    let n: i64 = m.insert(7, p);\n    match m.get(7) {{ Some(t) => {{ return 0 - rdt(t); }}, None => {{ return 0 - 5; }}, }}\n    return 0;"
                ),
            ),
        ),
        (
            "a chained call",
            tool(
                "record R { n: i64 }\nimpl R {\n    fn me(self: R) -> R { return R { n: self.n }; }\n    fn take(self: R, t: (i32, i64)) -> i64 { return rdt(t); }\n}\n",
                &format!("{p}{r}    return 0 - r.me().take(p);"),
            ),
        ),
        (
            "a method reached through a record field",
            tool(
                &format!("record R {{ n: i64 }}\nrecord H {{ r: R }}\n{take}"),
                &format!("{p}    let h: H = H {{ r: R {{ n: 1 }} }};\n    return 0 - h.r.take(p);"),
            ),
        ),
    ];
    let mut wrong: Vec<String> = Vec::new();
    let mut expect = |label: &str, src: &str, want: Result<i64, Vec<String>>| {
        let got = answer(src);
        if got != want {
            wrong.push(format!("{label}: got {got:?}, want {want:?}\n{src}"));
        }
    };
    let t071 = || -> Result<i64, Vec<String>> { Err(vec!["T071".to_string()]) };
    expect("the free function's twin (cf01)", &free, t071());
    for (label, src) in &witnesses {
        let twin = src.replace("(i64, i64)", "(i32, i64)");
        expect(&format!("{label}, accept twin"), &twin, Ok(1040));
        expect(label, src, t071());
    }
    let boolean = "module tool;\nrecord R { n: i64 }\nimpl R { fn inc(self: R, n: i64) -> i64 { return n + 1039; } }\npub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {\n    let b = true;\n    let r: R = R { n: 1 };\n    return 0 - r.inc(b);\n}\n";
    expect("a bool for an i64 (cf07b)", boolean, t071());
    // The entry's own programs: its width program, and the two routes by which an `Option<i32>`
    // reached a parameter of the enum type written without type arguments.
    let width = "module tool;
record Plain { k: i64 }
impl Plain {
    pub fn get(self: Plain, t: (i32, i64)) -> i64 {
        let (a, b) = t;
        return a.as_i64() * 100 + b;
    }
}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let p = Plain { k: 0 };
    let q: (i64, i64) = (1, 40);
    return 0 - p.get(q);
}
";
    let or_default = "fn or_default<T>(o: Option<T>, d: T) -> T {
    match o {
        Some(v) => { return v; },
        None => { return d; },
    }
    return d;
}
";
    let written = format!(
        "module tool;
record Holder<T> {{ v: T }}
impl Holder<T> {{
    pub fn peek(self: Holder<T>, o: Option) -> i64 {{ return or_default(o, 7); }}
}}
{or_default}pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {{
    let x: i32 = 5;
    let s: Option<i32> = Some(x);
    let pad = fn(v: i64) -> i64 {{ return v; }};
    let h: Holder<i64> = Holder {{ v: 0 }};
    return 0 - (h.peek(s) + pad(0));
}}
"
    );
    let inferred = format!(
        "module tool;
record Holder<T> {{ v: T }}
impl Holder<T> {{
    pub fn put(self: Holder<T>, x: T) -> i64 {{ return or_default(x, 7); }}
}}
{or_default}pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {{
    let x: i32 = 5;
    let s: Option<i32> = Some(x);
    let pad = fn(v: i64) -> i64 {{ return v; }};
    let h = Holder {{ v: None }};
    return 0 - (h.put(s) + pad(0));
}}
"
    );
    for src in [width.to_string(), written, inferred] {
        expect("the entry's program", &src, t071());
    }
    assert!(
        wrong.is_empty(),
        "{} programs answer wrongly:\n\n{}",
        wrong.len(),
        wrong.join("\n\n")
    );
}

/// Remediation defect IK-1 (car C7's first commit; C6's last review, its B1), pre-existing on
/// `main`: two instances of one generic shared one instance key, so the first instance's body,
/// checked at its own types, served the second, and the second's argument was read at the first's
/// layout. Every function type mangled to `fn`, so a free generic (m3), a method's own type
/// parameter (f8) or an impl's (p4, the survey's) called at two function types had one key; and an
/// associated function's key held its impl's type arguments only, so `Bx::rd2` called at two `U`s
/// had one (m1). They read 171798692840 and 171798691841000. A function type is mangled by its
/// parameters, result, linearity and effect row now, and an associated function's own type
/// arguments join its key, so each instance is checked at its own types: each pair gets its second
/// call's code (m3b, f5 and m3's T071; m1b and m1's T054; p4b and p4's T071). The review's six
/// programs that show the same fusion behind a type the body writes (f1 and m4, f6, f7, m1d, m4b)
/// are refused with their second instance's code too, now that car C8's last commit resolves the
/// written type (LA-1); before it they kept a T046 or T062 for it. Instances that were right stay
/// right: two `Vec`s of different function types (v1), an associated function's own type parameter
/// at two types (o6, which built a module the engine refused before; its concrete twin returns
/// 1040), and a generic record, a generic enum and a tuple at two function types (the survey's,
/// right before and after). Each program is the review's or the survey's, line breaks added. Every
/// program is answered before the one assertion, so a failure lists each wrong one.
#[test]
fn two_instances_of_one_generic_are_checked_apart() {
    let rdt = "fn rdt(t: (i32, i64)) -> i64 { let (a, b) = t; return a.as_i64() * 1000 + b; }\n";
    let wide = "fn(t: (i64, i64)) -> i64 { let (a, b) = t; return a * 1000 + b; }";
    let narrow = "fn(t: (i32, i64)) -> i64 { return rdt(t); }";
    let tool = |items: &str, body: &str| {
        format!(
            "module tool;\n{rdt}{items}pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {{\n{body}\n}}\n"
        )
    };
    let p = "    let p: (i64, i64) = (1, 40);\n";
    let r0 = "    let r: R0 = R0 { n: 1 };\n";
    // The two calls: the first at the wide function type, the second at the narrow one.
    let pair = |call: &str| {
        format!("{p}    let s: i64 = {call}({wide}, p);\n    return 0 - {call}({narrow}, p);")
    };
    let second = |call: &str| format!("{p}    return 0 - {call}({narrow}, p);");
    let ap = "fn ap<T>(g: T, a: (i64, i64)) -> i64 { return g(a); }\n";
    let ap_written = "fn ap<T>(g: T, a: (i64, i64)) -> i64 { let h: T = g; return h(a); }\n";
    let ap_vec = "fn ap<T>(g: T, a: (i64, i64)) -> i64 { let mut v: Vec<T> = Vec::new(); let n: i64 = v.push(g); let h: T = v.get(0); return h(a); }\n";
    let ap_closure = "fn ap<T>(g: T, a: (i64, i64)) -> i64 { let w = fn(h: T) -> i64 { return h(a); }; return w(g); }\n";
    let method = |body: &str| {
        format!(
            "record R0 {{ n: i64 }}\nimpl R0 {{ fn ap<U>(self: R0, g: U, a: (i64, i64)) -> i64 {{ {body} }} }}\n"
        )
    };
    let assoc = |name: &str, body: &str| {
        format!(
            "record Bx<T> {{ val: T }}\nimpl Bx<T> {{ fn {name}<U>(t: T, u: U) -> i64 {{ {body} }} }}\n"
        )
    };
    let two_tuples = |call: &str| {
        format!(
            "    let k: i32 = 7;\n{p}    let s: i64 = {call}(k, p);\n    let q: (i32, i64) = (1, 40);\n    return 0 - {call}(k, q);"
        )
    };
    let holder = "record H<T> { f: T }\nimpl H<T> { fn ap(self: H<T>, a: (i64, i64)) -> i64 { let g = self.f; return g(a); } }\n";
    let refused: [(&str, String, &[&str]); 13] = [
        ("m3, a free generic", tool(ap, &pair("ap")), &["T071"]),
        (
            "m3b, m3's second call alone",
            tool(ap, &second("ap")),
            &["T071"],
        ),
        (
            "f5, the concrete twin of m3's second instance",
            tool(
                "fn ap(g: Fn((i32, i64)) -> i64, a: (i64, i64)) -> i64 { let h: Fn((i32, i64)) -> i64 = g; return h(a); }\n",
                &second("ap"),
            ),
            &["T071"],
        ),
        (
            "f8, a method's own type parameter",
            tool(&method("return g(a);"), &format!("{r0}{}", pair("r.ap"))),
            &["T071"],
        ),
        (
            "m1, an associated function's own type parameter",
            tool(
                &assoc("rd2", "let (a, b) = u; return a * 1000 + b;"),
                &two_tuples("Bx::rd2"),
            ),
            &["T054"],
        ),
        (
            "m1b, m1's second call alone",
            tool(
                &assoc("rd2", "let (a, b) = u; return a * 1000 + b;"),
                "    let k: i32 = 7;\n    let q: (i32, i64) = (1, 40);\n    return 0 - Bx::rd2(k, q);",
            ),
            &["T054"],
        ),
        (
            "p4, an impl's type parameter (the survey's)",
            tool(
                holder,
                &format!(
                    "{p}    let h1 = H {{ f: {wide} }};\n    let s: i64 = h1.ap(p);\n    let h2 = H {{ f: {narrow} }};\n    return 0 - h2.ap(p);"
                ),
            ),
            &["T071"],
        ),
        (
            "p4b, p4's second call alone",
            tool(
                holder,
                &format!("{p}    let h2 = H {{ f: {narrow} }};\n    return 0 - h2.ap(p);"),
            ),
            &["T071"],
        ),
        (
            "f1, m3 with `let h: T = g;`",
            tool(ap_written, &pair("ap")),
            &["T071"],
        ),
        (
            "f6, a `Vec<T>` in the body",
            tool(ap_vec, &pair("ap")),
            &["T071"],
        ),
        (
            "f7, f8 with `let h: U = g;`",
            tool(
                &method("let h: U = g; return h(a);"),
                &format!("{r0}{}", pair("r.ap")),
            ),
            &["T071"],
        ),
        (
            "m1d, m1 with `let y: U = u;`",
            tool(
                &assoc("rd3", "let y: U = u; let (a, b) = y; return a * 1000 + b;"),
                &two_tuples("Bx::rd3"),
            ),
            &["T054"],
        ),
        (
            "m4b, `T` in a closure's annotation",
            tool(ap_closure, &pair("ap")),
            &["T071"],
        ),
    ];
    let right: [(&str, String); 6] = [
        (
            "v1, two `Vec`s of different function types",
            tool(
                "",
                &format!(
                    "    let mut a: Vec<Fn((i64, i64)) -> i64> = Vec::new();\n    let n1: i64 = a.push({wide});\n    let mut b: Vec<Fn((i32, i64)) -> i64> = Vec::new();\n    let n2: i64 = b.push({narrow});\n    let f = a.get(0);\n    let g = b.get(0);\n    let p: (i64, i64) = (1, 40);\n    let q: (i32, i64) = (1, 40);\n    return 0 - (f(p) + g(q) - 1040);"
                ),
            ),
        ),
        (
            "o6, an associated function's own type parameter at two types",
            tool(
                "record Bx<T> { val: T }\nimpl Bx<T> { fn pick<U>(t: T, u: U) -> U { return u; } }\n",
                "    let a: i32 = 7;\n    let s: i64 = Bx::pick(a, 5);\n    let p: (i32, i64) = (1, 40);\n    let q: (i32, i64) = Bx::pick(a, p);\n    return 0 - rdt(q);",
            ),
        ),
        (
            "o6's concrete twin",
            tool(
                "fn pick_a(t: i32, u: i64) -> i64 { return u; }\nfn pick_b(t: i32, u: (i32, i64)) -> (i32, i64) { return u; }\n",
                "    let a: i32 = 7;\n    let s: i64 = pick_a(a, 5);\n    let p: (i32, i64) = (1, 40);\n    let q: (i32, i64) = pick_b(a, p);\n    return 0 - rdt(q);",
            ),
        ),
        (
            "p5, a generic record at two function types",
            tool(
                "record H<T> { f: T, n: i64 }\n",
                &format!(
                    "    let h1 = H {{ f: {wide}, n: 1000 }};\n    let h2 = H {{ f: {narrow}, n: 40 }};\n    let g1 = h1.f;\n    let g2 = h2.f;\n    let p: (i64, i64) = (0, h1.n);\n    let q: (i32, i64) = (0, h2.n);\n    return 0 - (g1(p) + g2(q));"
                ),
            ),
        ),
        (
            "p6, a generic enum at two function types",
            tool(
                "enum E<T> { A(T, i64), B }\nfn n1(e: E<Fn((i64, i64)) -> i64>) -> i64 { match e { E::A(g, n) => { let p: (i64, i64) = (0, n); return g(p); }, E::B => { return 0; }, } return 0; }\nfn n2(e: E<Fn((i32, i64)) -> i64>) -> i64 { match e { E::A(g, n) => { let q: (i32, i64) = (0, n); return g(q); }, E::B => { return 0; }, } return 0; }\n",
                &format!(
                    "    let e1: E<Fn((i64, i64)) -> i64> = E::A({wide}, 1000);\n    let e2: E<Fn((i32, i64)) -> i64> = E::A({narrow}, 40);\n    return 0 - (n1(e1) + n2(e2));"
                ),
            ),
        ),
        (
            "p7, two tuples holding different function types",
            tool(
                "",
                &format!(
                    "    let t1 = ({wide}, 1000);\n    let t2 = ({narrow}, 40);\n    let (g1, m) = t1;\n    let (g2, k) = t2;\n    let p: (i64, i64) = (0, m);\n    let q: (i32, i64) = (0, k);\n    return 0 - (g1(p) + g2(q));"
                ),
            ),
        ),
    ];
    let mut wrong: Vec<String> = Vec::new();
    for (label, src, codes) in &refused {
        let want: Result<i64, Vec<String>> = Err(codes.iter().map(|c| c.to_string()).collect());
        let got = answer(src);
        if got != want {
            wrong.push(format!("{label}: got {got:?}, want {want:?}\n{src}"));
        }
    }
    for (label, src) in &right {
        let got = answer(src);
        if got != Ok(1040) {
            wrong.push(format!("{label}: got {got:?}, want Ok(1040)\n{src}"));
        }
    }
    assert!(
        wrong.is_empty(),
        "{} programs answer wrongly:\n\n{}",
        wrong.len(),
        wrong.join("\n\n")
    );
}

/// A control's label, its program, and its answer: the value it returns or the codes refusing it.
type ControlRow<'a> = (&'a str, &'a str, Result<i64, Vec<String>>);

/// IK-1's third part (car C7, round 2; C7's first review, its B1), pre-existing on `main`: three
/// more spellings gave two instances one key, so the first instance's body served the second and
/// its argument was read at the first's layout, or the engine refused the module. A record named
/// `ref_P` spells as `&P` does (and one named `mut_P` as `&mut P`), a record named `error` as a type
/// nothing determined, and a function or method named like an instance (`ap__i64`, `get__i64`) as
/// that instance. Distinct keys did not reach them; the backstop does: a key already bound to other
/// type arguments, or equal to a declared function's or method's name, is refused (T285), so each
/// is refused where it read 171798692840, 171798691842040, 777 or 3113, or built a module the
/// engine refused. Their controls, the same programs with the record or function named apart, keep
/// their answers. Each program is the review's witness. Every program is answered before the one
/// assertion.
#[test]
fn one_instance_name_serves_one_instance() {
    let refused: [(&str, &str, &[&str]); 8] = [
        (
            "k11b, a record named `ref_P` beside `&P`",
            r#"module tool;
fn rdt(t: (i32, i64)) -> i64 { let (a, b) = t; return a.as_i64() * 1000 + b; }
fn rd64(t: (i64, i64)) -> i64 { let (a, b) = t; return a * 1000 + b; }
record P { a: i64, b: i64 }
record ref_P { a: i32, b: i64 }
fn rd<T>(x: T) -> i64 { return x.a.as_i64() * 1000 + x.b; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let p: P = P { a: 1, b: 40 };
    let r: ref_P = ref_P { a: 1, b: 40 };
    let s: i64 = rd(r);
    return 0 - rd(&p);
}
"#,
            &["T285"],
        ),
        (
            "k11e, the same, the reference first",
            r#"module tool;
fn rdt(t: (i32, i64)) -> i64 { let (a, b) = t; return a.as_i64() * 1000 + b; }
fn rd64(t: (i64, i64)) -> i64 { let (a, b) = t; return a * 1000 + b; }
record P { a: i64, b: i64 }
record ref_P { a: i32, b: i64 }
fn rd<T>(x: T) -> i64 { return x.a * 1000 + x.b; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let p: P = P { a: 1, b: 40 };
    let r: ref_P = ref_P { a: 1, b: 40 };
    let s: i64 = rd(&p);
    return 0 - s - rd(r);
}
"#,
            &["T285"],
        ),
        (
            "k11g, `&mut P` beside `&` of a record named `mut_P`",
            r#"module tool;
fn rdt(t: (i32, i64)) -> i64 { let (a, b) = t; return a.as_i64() * 1000 + b; }
fn rd64(t: (i64, i64)) -> i64 { let (a, b) = t; return a * 1000 + b; }
record P { a: i64, b: i64 }
record mut_P { a: i32, b: i64 }
fn rd<T>(x: T) -> i64 { return x.a.as_i64() * 1000 + x.b; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let mut p: P = P { a: 1, b: 40 };
    let r: mut_P = mut_P { a: 1, b: 40 };
    let s: i64 = rd(&r);
    return 0 - rd(&mut p);
}
"#,
            &["T285"],
        ),
        (
            "k11k, a record named `error` beside a type nothing determined",
            r#"module tool;
fn rdt(t: (i32, i64)) -> i64 { let (a, b) = t; return a.as_i64() * 1000 + b; }
fn rd64(t: (i64, i64)) -> i64 { let (a, b) = t; return a * 1000 + b; }
record error { a: i64, b: i64 }
fn rde<T>(o: Option<T>) -> i64 { match o { Some(v) => { return rdt(v); }, None => { return 7; }, } return 7; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let s: i64 = rde(Option::None);
    let e: error = error { a: 1, b: 40 };
    let got: i64 = rde(Option::Some(e));
    if got == 1040 { return 0 - 1040; }
    if got < 0 { return 0 - 555; }
    return 0 - 777;
}
"#,
            &["T285", "T285"],
        ),
        (
            "k15, a function named `ap__i64` beside `ap<T>` at `i64`",
            r#"module tool;
fn rdt(t: (i32, i64)) -> i64 { let (a, b) = t; return a.as_i64() * 1000 + b; }
fn rd64(t: (i64, i64)) -> i64 { let (a, b) = t; return a * 1000 + b; }
fn ap<T>(x: T) -> i64 { return 1040; }
fn ap__i64(x: i64) -> i64 { return 7; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let k: i64 = 1;
    return 0 - ap(k) - ap__i64(k) - 1033;
}
"#,
            &["T285"],
        ),
        (
            "k15c, the same, the function reading another layout",
            r#"module tool;
fn rdt(t: (i32, i64)) -> i64 { let (a, b) = t; return a.as_i64() * 1000 + b; }
fn rd64(t: (i64, i64)) -> i64 { let (a, b) = t; return a * 1000 + b; }
fn ap<T>(x: T) -> i64 { return 1040; }
fn ap__i64(x: (i32, i64)) -> i64 { return rdt(x); }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let k: i64 = 1;
    let q: (i32, i64) = (1, 40);
    return 0 - ap(k) - ap__i64(q);
}
"#,
            &["T285"],
        ),
        (
            "k15d, the same, the function called first",
            r#"module tool;
fn rdt(t: (i32, i64)) -> i64 { let (a, b) = t; return a.as_i64() * 1000 + b; }
fn rd64(t: (i64, i64)) -> i64 { let (a, b) = t; return a * 1000 + b; }
fn ap<T>(x: T) -> i64 { return 1040; }
fn ap__i64(x: (i32, i64)) -> i64 { return rdt(x); }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let k: i64 = 1;
    let q: (i32, i64) = (1, 40);
    return 0 - ap__i64(q) - ap(k);
}
"#,
            &["T285"],
        ),
        (
            "k15e, a method named `get__i64` beside `get<U>` at `i64`",
            r#"module tool;
fn rdt(t: (i32, i64)) -> i64 { let (a, b) = t; return a.as_i64() * 1000 + b; }
fn rd64(t: (i64, i64)) -> i64 { let (a, b) = t; return a * 1000 + b; }
record Bx<T> { val: T }
impl Bx<T> { fn get(self: Bx<T>) -> i64 { return 1040; } }
record Cx { n: i64 }
impl Cx { fn get<U>(self: Cx, u: U) -> i64 { return 1040; } fn get__i64(self: Cx, u: i64) -> i64 { return 7; } }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let c: Cx = Cx { n: 1 };
    let k: i64 = 1;
    return 0 - c.get(k) - c.get__i64(k) - 1033;
}
"#,
            &["T285"],
        ),
    ];
    let controls: [ControlRow; 4] = [
        (
            "k11f, the record named `rf_P` (2080)",
            r#"module tool;
fn rdt(t: (i32, i64)) -> i64 { let (a, b) = t; return a.as_i64() * 1000 + b; }
fn rd64(t: (i64, i64)) -> i64 { let (a, b) = t; return a * 1000 + b; }
record P { a: i64, b: i64 }
record rf_P { a: i32, b: i64 }
fn rd<T>(x: T) -> i64 { return x.a.as_i64() * 1000 + x.b; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let p: P = P { a: 1, b: 40 };
    let r: rf_P = rf_P { a: 1, b: 40 };
    let s: i64 = rd(r);
    return 0 - s - rd(&p);
}
"#,
            Ok(2080),
        ),
        (
            "k15b, the function named `ap_i64` (2080)",
            r#"module tool;
fn rdt(t: (i32, i64)) -> i64 { let (a, b) = t; return a.as_i64() * 1000 + b; }
fn rd64(t: (i64, i64)) -> i64 { let (a, b) = t; return a * 1000 + b; }
fn ap<T>(x: T) -> i64 { return 1040; }
fn ap_i64(x: i64) -> i64 { return 7; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let k: i64 = 1;
    return 0 - ap(k) - ap_i64(k) - 1033;
}
"#,
            Ok(2080),
        ),
        (
            "k11j, the record named `errorx`, its instance not fitting `rdt`",
            r#"module tool;
fn rdt(t: (i32, i64)) -> i64 { let (a, b) = t; return a.as_i64() * 1000 + b; }
fn rd64(t: (i64, i64)) -> i64 { let (a, b) = t; return a * 1000 + b; }
record errorx { a: i64, b: i64 }
fn rde<T>(o: Option<T>) -> i64 { match o { Some(v) => { return rdt(v); }, None => { return 7; }, } return 7; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let s: i64 = rde(Option::None);
    let e: errorx = errorx { a: 1, b: 40 };
    return 0 - rde(Option::Some(e));
}
"#,
            Err(vec!["T071".to_string()]),
        ),
        (
            "k11l, the record's instance alone",
            r#"module tool;
fn rdt(t: (i32, i64)) -> i64 { let (a, b) = t; return a.as_i64() * 1000 + b; }
fn rd64(t: (i64, i64)) -> i64 { let (a, b) = t; return a * 1000 + b; }
record error { a: i64, b: i64 }
fn rde<T>(o: Option<T>) -> i64 { match o { Some(v) => { return rdt(v); }, None => { return 7; }, } return 7; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let e: error = error { a: 1, b: 40 };
    return 0 - rde(Option::Some(e));
}
"#,
            Err(vec!["T071".to_string()]),
        ),
    ];
    let mut wrong: Vec<String> = Vec::new();
    for (label, src, codes) in &refused {
        let want: Result<i64, Vec<String>> = Err(codes.iter().map(|c| c.to_string()).collect());
        let got = answer(src);
        if got != want {
            wrong.push(format!("{label}: got {got:?}, want {want:?}\n{src}"));
        }
    }
    for (label, src, want) in &controls {
        let got = answer(src);
        if got != *want {
            wrong.push(format!("{label}: got {got:?}, want {want:?}\n{src}"));
        }
    }
    assert!(
        wrong.is_empty(),
        "{} programs answer wrongly:\n\n{}",
        wrong.len(),
        wrong.join("\n\n")
    );
}

// ── known gaps (tests/attack/KNOWN_GAPS.md) ─────────────────────────────────

/// IK-1, its fourth part (car C8's first and third commits; C7's last review, its B1;
/// pre-existing on `main`): two generics whose instances spell one key at the same type arguments
/// shared one body. C7's backstop bound an instance key to the type arguments it was first
/// reserved with, not to the generic that reserved it, so a free generic `Bx__rd<T>` beside the
/// method `Bx<T>::rd`, both at `i64`, filed one instance and the second call ran the first's body:
/// g09 read 171798691842040 where 2080 is meant, the others called the wrong function (2080 or 14
/// where 1047 is meant) and g02 built a module the engine refused. Car C8's first commit binds the
/// key to its generic as well, which refused each with T285; its third files a method by its
/// mangled name with the module's item names, so each pair is refused before any instance, at its
/// two declarations (N002), each row exactly. The control, the free generic named apart, still
/// returns 2080. The third commit's rule has a cost, pinned as the last three rows: it refuses two
/// declared functions of one qualified name whatever their instances and whichever of them is
/// called, so programs `main` ran right are N002 since: g13, a free generic `Bx__get<T>` at `bool`
/// beside the method `Bx<T>::get` at `Bx<i64>` (two keys, 1047 on `main` and at the car's first two
/// commits), and a method beside a free function of its mangled name where only one of the two is
/// called and it is the one defined last (c02, the method, 1040; c02c, the free function, 7; C8's
/// first review, its N1). Where the one called is defined first, `main`'s function table, which
/// keeps the last of a name, ran the other body (7 and 1040), and the refusal is a fix.
#[test]
fn two_generics_that_spell_one_key_are_refused() {
    let rows: [ControlRow; 15] = [
        (
            "g09, the free generic `Bx__rd<T>` beside the method `Bx<T>::rd` (2080 meant)",
            r#"module tool;
record Bx<T> { val: T, w: i64 }
impl Bx<T> { fn rd(self: Bx<T>, t: (i64, i64)) -> i64 { let (a, b) = t; return a * 1000 + b; } }
fn Bx__rd<T>(b: Bx<T>, t: (i32, i64)) -> i64 { let (a, b) = t; return a.as_i64() * 1000 + b; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let b: Bx<i64> = Bx { val: 1, w: 1 };
    let c: Bx<i64> = Bx { val: 1, w: 1 };
    let p: (i64, i64) = (1, 40);
    let q: (i32, i64) = (1, 40);
    return 0 - b.rd(p) - Bx__rd(c, q);
}
"#,
            Err(vec!["N002".to_string()]),
        ),
        (
            "g09b, g09 with the free generic called first (2080 meant)",
            r#"module tool;
record Bx<T> { val: T, w: i64 }
impl Bx<T> { fn rd(self: Bx<T>, t: (i64, i64)) -> i64 { let (a, b) = t; return a * 1000 + b; } }
fn Bx__rd<T>(b: Bx<T>, t: (i32, i64)) -> i64 { let (a, b) = t; return a.as_i64() * 1000 + b; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let b: Bx<i64> = Bx { val: 1, w: 1 };
    let c: Bx<i64> = Bx { val: 1, w: 1 };
    let p: (i64, i64) = (1, 40);
    let q: (i32, i64) = (1, 40);
    return 0 - Bx__rd(c, q) - b.rd(p);
}
"#,
            Err(vec!["N002".to_string()]),
        ),
        (
            "g04, one wasm signature, the method called first (1047 meant)",
            r#"module tool;
record Cx { n: i64 }
impl Cx { fn get<U>(self: Cx, u: U) -> i64 { return 1040; } }
fn Cx__get<T>(c: Cx, x: T) -> i64 { return 7; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let c: Cx = Cx { n: 1 };
    let d: Cx = Cx { n: 1 };
    let k: i64 = 1;
    return 0 - c.get(k) - Cx__get(d, k);
}
"#,
            Err(vec!["N002".to_string()]),
        ),
        (
            "g04b, g04 with the free generic called first (1047 meant)",
            r#"module tool;
record Cx { n: i64 }
impl Cx { fn get<U>(self: Cx, u: U) -> i64 { return 1040; } }
fn Cx__get<T>(c: Cx, x: T) -> i64 { return 7; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let c: Cx = Cx { n: 1 };
    let d: Cx = Cx { n: 1 };
    let k: i64 = 1;
    return 0 - Cx__get(d, k) - c.get(k);
}
"#,
            Err(vec!["N002".to_string()]),
        ),
        (
            "g08, beside a generic impl's method of one signature (1047 meant)",
            r#"module tool;
record Bx<T> { val: T, w: i64 }
impl Bx<T> { fn get(self: Bx<T>) -> i64 { return 1040; } }
fn Bx__get<T>(b: Bx<T>) -> i64 { return 7; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let b: Bx<i64> = Bx { val: 1, w: 1 };
    let c: Bx<i64> = Bx { val: 1, w: 1 };
    return 0 - b.get() - Bx__get(c);
}
"#,
            Err(vec!["N002".to_string()]),
        ),
        (
            "g08b, g08 with the free generic called first (1047 meant)",
            r#"module tool;
record Bx<T> { val: T, w: i64 }
impl Bx<T> { fn get(self: Bx<T>) -> i64 { return 1040; } }
fn Bx__get<T>(b: Bx<T>) -> i64 { return 7; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let b: Bx<i64> = Bx { val: 1, w: 1 };
    let c: Bx<i64> = Bx { val: 1, w: 1 };
    return 0 - Bx__get(c) - b.get();
}
"#,
            Err(vec!["N002".to_string()]),
        ),
        (
            "g10, beside an associated function (1047 meant)",
            r#"module tool;
record Bx<T> { val: T, w: i64 }
impl Bx<T> { fn mk(x: T) -> i64 { return 1040; } }
fn Bx__mk<T>(x: T) -> i64 { return 7; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let k: i64 = 1;
    return 0 - Bx::mk(k) - Bx__mk(k);
}
"#,
            Err(vec!["N002".to_string()]),
        ),
        (
            "g10b, g10 with the free generic called first (1047 meant)",
            r#"module tool;
record Bx<T> { val: T, w: i64 }
impl Bx<T> { fn mk(x: T) -> i64 { return 1040; } }
fn Bx__mk<T>(x: T) -> i64 { return 7; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let k: i64 = 1;
    return 0 - Bx__mk(k) - Bx::mk(k);
}
"#,
            Err(vec!["N002".to_string()]),
        ),
        (
            "g12, beside a method with a type parameter of its own (1047 meant)",
            r#"module tool;
record Bx<T> { val: T, w: i64 }
impl Bx<T> { fn get<U>(self: Bx<T>, u: U) -> i64 { return 1040; } }
fn Bx__get<A, B>(b: Bx<A>, u: B) -> i64 { return 7; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let b: Bx<i64> = Bx { val: 1, w: 1 };
    let c: Bx<i64> = Bx { val: 1, w: 1 };
    return 0 - b.get(true) - Bx__get(c, true);
}
"#,
            Err(vec!["N002".to_string()]),
        ),
        (
            "p08, beside a trait impl's method (1047 meant)",
            r#"module tool;
record Bx<T> { val: T, w: i64 }
trait Sh { fn sh(self: Self) -> i64; }
impl Sh for Bx<T> { fn sh(self: Bx<T>) -> i64 { return 1040; } }
fn Bx__sh<T>(b: Bx<T>) -> i64 { return 7; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let b: Bx<i64> = Bx { val: 1, w: 1 };
    let c: Bx<i64> = Bx { val: 1, w: 1 };
    return 0 - b.sh() - Bx__sh(c);
}
"#,
            Err(vec!["N002".to_string()]),
        ),
        (
            "g09c, the control: the free generic named `Bx_rd`",
            r#"module tool;
record Bx<T> { val: T, w: i64 }
impl Bx<T> { fn rd(self: Bx<T>, t: (i64, i64)) -> i64 { let (a, b) = t; return a * 1000 + b; } }
fn Bx_rd<T>(b: Bx<T>, t: (i32, i64)) -> i64 { let (a, b) = t; return a.as_i64() * 1000 + b; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let b: Bx<i64> = Bx { val: 1, w: 1 };
    let c: Bx<i64> = Bx { val: 1, w: 1 };
    let p: (i64, i64) = (1, 40);
    let q: (i32, i64) = (1, 40);
    return 0 - b.rd(p) - Bx_rd(c, q);
}
"#,
            Ok(2080),
        ),
        (
            "g02, beside a generic impl's method of another signature (1047 meant)",
            r#"module tool;
record Bx<T> { val: T, w: i64 }
impl Bx<T> { fn get(self: Bx<T>) -> i64 { return self.w; } }
fn Bx__get<T>(x: T) -> i64 { return 7; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let b: Bx<i64> = Bx { val: 1, w: 1040 };
    let k: i64 = 1;
    return 0 - b.get() - Bx__get(k);
}
"#,
            Err(vec!["N002".to_string()]),
        ),
        (
            "g13, `Bx__get<T>` at `bool` beside `Bx<T>::get` at `Bx<i64>`: two keys, 1047 before",
            r#"module tool;
record Bx<T> { val: T, w: i64 }
impl Bx<T> { fn get(self: Bx<T>) -> i64 { return 1040; } }
fn Bx__get<T>(b: T) -> i64 { return 7; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let b: Bx<i64> = Bx { val: 1, w: 1 };
    return 0 - b.get() - Bx__get(true);
}
"#,
            Err(vec!["N002".to_string()]),
        ),
        (
            "c02, a plain `Cx__get` nothing calls, defined first; the method last and called (1040 on `main`)",
            r#"module tool;
record Cx { n: i64 }
fn Cx__get(c: Cx, x: i64) -> i64 { return 7; }
impl Cx { fn get(self: Cx, u: i64) -> i64 { return 1040; } }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let c: Cx = Cx { n: 1 }; let k: i64 = 1; return 0 - c.get(k); }
"#,
            Err(vec!["N002".to_string()]),
        ),
        (
            "c02c, the method defined first, only the plain `Cx__get` called (7 on `main`)",
            r#"module tool;
record Cx { n: i64 }
impl Cx { fn get(self: Cx, u: i64) -> i64 { return 1040; } }
fn Cx__get(c: Cx, x: i64) -> i64 { return 7; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let c: Cx = Cx { n: 1 }; let k: i64 = 1; return 0 - Cx__get(c, k); }
"#,
            Err(vec!["N002".to_string()]),
        ),
    ];
    let mut wrong: Vec<String> = Vec::new();
    for (label, src, measured) in &rows {
        let got = answer(src);
        if got != *measured {
            wrong.push(format!("{label}: got {got:?}, want {measured:?}\n{src}"));
        }
    }
    assert!(
        wrong.is_empty(),
        "{} programs answer wrongly:\n\n{}",
        wrong.len(),
        wrong.join("\n\n")
    );
}

/// IK-1, its fifth part (car C8's second commit; C7's last review, its B2; pre-existing on
/// `main`): a generic record's instance at the unit type beside one at a record named `unit`
/// shared one layout. The lowering files a record instance's field layout by its mangled name,
/// and `unit` spells both the unit type and the record, so `Bx<()>` and `Bx<unit>` are both
/// `Bx__unit` and the first layout filed served both: r01 read 171798693872 where 1040 is meant,
/// r02 (the other order) 40 and w02 (through two generics) 171798693864. The name is checked
/// where it is filed now, and a second layout that differs is refused (Y003), each row exactly.
/// Instances whose fields lie alike still share one layout (r04: `Bx` at `&P` beside `Bx` at a
/// record named `ref_P`, both one pointer, returns 2080), and the control returns 1040.
#[test]
fn a_record_instance_at_unit_beside_a_record_named_unit_is_refused() {
    let rows: [ControlRow; 5] = [
        (
            "r01, `Bx` at the unit type beside `Bx` at a record named `unit` (1040 meant)",
            r#"module tool;
record unit { a: i64 }
record Bx<T> { v: T, w: i64 }
fn nothing<T>(x: T) { }
fn f1() -> i64 { let b = Bx { v: nothing(1), w: 1000 }; return b.w; }
fn f2() -> i64 { let u = unit { a: 7 }; let b = Bx { v: u, w: 40 }; return b.w; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    return 0 - f1() - f2();
}
"#,
            Err(vec!["Y003".to_string()]),
        ),
        (
            "r02, r01 with the record-named instance written first (1040 meant)",
            r#"module tool;
record unit { a: i64 }
record Bx<T> { v: T, w: i64 }
fn nothing<T>(x: T) { }
fn f2() -> i64 { let u = unit { a: 7 }; let b = Bx { v: u, w: 40 }; return b.w; }
fn f1() -> i64 { let b = Bx { v: nothing(1), w: 1000 }; return b.w; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    return 0 - f2() - f1();
}
"#,
            Err(vec!["Y003".to_string()]),
        ),
        (
            "w02, r01 through two generics that write no type (1040 meant)",
            r#"module tool;
record unit { a: i64 }
record Bx<T> { v: T, w: i64 }
fn nothing<T>(x: T) { }
fn mk1<T>(x: T @Mut) -> i64 { let b = Bx { v: x, w: 1000 }; return b.w; }
fn mk2<T>(x: T @Mut) -> i64 { let b = Bx { v: x, w: 40 }; return b.w; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let u = unit { a: 7 };
    return 0 - mk1(nothing(1)) - mk2(u);
}
"#,
            Err(vec!["Y003".to_string()]),
        ),
        (
            "r03, the control: `Bx` at the unit type alone, and a record named `unt`",
            r#"module tool;
record unt { a: i64 }
record Bx<T> { v: T, w: i64 }
fn nothing<T>(x: T) { }
fn f1() -> i64 { let b = Bx { v: nothing(1), w: 1000 }; return b.w; }
fn f2() -> i64 { let u = unt { a: 7 }; let b = Bx { v: u, w: 40 }; return b.w; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    return 0 - f1() - f2();
}
"#,
            Ok(1040),
        ),
        (
            "r04, `Bx` at `&P` beside `Bx` at a record named `ref_P`: one name, fields alike",
            r#"module tool;
record P { a: i64, b: i64 }
record ref_P { a: i32, b: i64 }
record Bx<T> { v: T, w: i64 }
fn f1() -> i64 { let p: P = P { a: 1, b: 40 }; let b = Bx { v: &p, w: 0 }; return b.v.a * 1000 + b.v.b + b.w; }
fn f2() -> i64 { let r: ref_P = ref_P { a: 1, b: 40 }; let b = Bx { v: r, w: 0 }; return b.v.a.as_i64() * 1000 + b.v.b + b.w; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    return 0 - f1() - f2();
}
"#,
            Ok(2080),
        ),
    ];
    let mut wrong: Vec<String> = Vec::new();
    for (label, src, measured) in &rows {
        let got = answer(src);
        if got != *measured {
            wrong.push(format!("{label}: got {got:?}, want {measured:?}\n{src}"));
        }
    }
    assert!(
        wrong.is_empty(),
        "{} programs answer wrongly:\n\n{}",
        wrong.len(),
        wrong.join("\n\n")
    );
}

/// IK-1, its sixth part (car C8's third commit; C7's last review, its S1; pre-existing on
/// `main`): a method and a plain function spelled like its mangled name shared one name, and one
/// body ran for both: `Cx::get` beside a plain `Cx__get` of one signature returned 14 (n01) and
/// 2080 (n01b, the plain function first) where 1047 is meant. Name resolution files a method by
/// its mangled name with the module's item names now, so the pair is refused at its two
/// declarations (N002), each row exactly; named apart (`Cx_get`) it returns 1047.
#[test]
fn a_method_beside_a_plain_function_of_its_spelling_is_refused() {
    let rows: [ControlRow; 3] = [
        (
            "n01, `Cx::get` beside a plain `Cx__get` (1047 meant)",
            r#"module tool;
record Cx { n: i64 }
impl Cx { fn get(self: Cx, u: i64) -> i64 { return 1040; } }
fn Cx__get(c: Cx, x: i64) -> i64 { return 7; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let c: Cx = Cx { n: 1 };
    let d: Cx = Cx { n: 1 };
    let k: i64 = 1;
    return 0 - c.get(k) - Cx__get(d, k);
}
"#,
            Err(vec!["N002".to_string()]),
        ),
        (
            "n01b, n01 with the plain function defined first (1047 meant)",
            r#"module tool;
record Cx { n: i64 }
fn Cx__get(c: Cx, x: i64) -> i64 { return 7; }
impl Cx { fn get(self: Cx, u: i64) -> i64 { return 1040; } }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let c: Cx = Cx { n: 1 };
    let d: Cx = Cx { n: 1 };
    let k: i64 = 1;
    return 0 - c.get(k) - Cx__get(d, k);
}
"#,
            Err(vec!["N002".to_string()]),
        ),
        (
            "n01c, the control: the plain function named `Cx_get`",
            r#"module tool;
record Cx { n: i64 }
impl Cx { fn get(self: Cx, u: i64) -> i64 { return 1040; } }
fn Cx_get(c: Cx, x: i64) -> i64 { return 7; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let c: Cx = Cx { n: 1 };
    let d: Cx = Cx { n: 1 };
    let k: i64 = 1;
    return 0 - c.get(k) - Cx_get(d, k);
}
"#,
            Ok(1047),
        ),
    ];
    let mut wrong: Vec<String> = Vec::new();
    for (label, src, measured) in &rows {
        let got = answer(src);
        if got != *measured {
            wrong.push(format!("{label}: got {got:?}, want {measured:?}\n{src}"));
        }
    }
    assert!(
        wrong.is_empty(),
        "{} programs answer wrongly:\n\n{}",
        wrong.len(),
        wrong.join("\n\n")
    );
}

/// IK-1, around its sixth part (car C8): definitions that meet at one name where an underscore
/// meets the `__` that joins a mangled name, and a function the source names like a closure the
/// compiler lifts, are each refused with an ordinary code where they were refused only by the
/// formal check's internal I013 (a2, the closure-named function) or by the backstop (a1): a1's
/// two instances spell one key at other type arguments (T285); a2's two methods are filed under
/// one mangled name (N002); the closure-named function and the lifted closure are two functions
/// the lowering would file under one name (Y003). The control, named apart, returns 1047.
#[test]
fn definitions_that_meet_at_one_name_are_refused_with_ordinary_codes() {
    let rows: [ControlRow; 4] = [
        (
            "a1, `a_<T>` at a record `b` beside `a<T>` at a record `_b`: both key `tool::a___b`",
            r#"module tool;
record b { v: i64 }
record _b { v: i64 }
fn a<T>(x: T) -> i64 { return 1040; }
fn a_<T>(x: T) -> i64 { return 7; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let p: _b = _b { v: 1 };
    let q: b = b { v: 1 };
    return 0 - a(p) - a_(q);
}
"#,
            Err(vec!["T285".to_string()]),
        ),
        (
            "a2, `Bx::_rd` beside `Bx_::rd`: both are named `tool::Bx___rd`",
            r#"module tool;
record Bx { v: i64 }
record Bx_ { v: i64 }
impl Bx { fn _rd(self: Bx) -> i64 { return 1040; } }
impl Bx_ { fn rd(self: Bx_) -> i64 { return 7; } }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let p: Bx = Bx { v: 1 };
    let q: Bx_ = Bx_ { v: 1 };
    return 0 - p._rd() - q.rd();
}
"#,
            Err(vec!["N002".to_string()]),
        ),
        (
            "a function the source names `__closure_0` beside a lifted closure of that name",
            r#"module tool;
fn __closure_0(x: i64) -> i64 { return 7; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let f = fn(y: i64) -> i64 { return 1040; };
    let a: i64 = f(1);
    let b: i64 = __closure_0(1);
    return 0 - a - b;
}
"#,
            Err(vec!["Y003".to_string()]),
        ),
        (
            "the control: the function named `closure_0`",
            r#"module tool;
fn closure_0(x: i64) -> i64 { return 7; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let f = fn(y: i64) -> i64 { return 1040; };
    let a: i64 = f(1);
    let b: i64 = closure_0(1);
    return 0 - a - b;
}
"#,
            Ok(1047),
        ),
    ];
    let mut wrong: Vec<String> = Vec::new();
    for (label, src, want) in &rows {
        let got = answer(src);
        if got != *want {
            wrong.push(format!("{label}: got {got:?}, want {want:?}\n{src}"));
        }
    }
    assert!(
        wrong.is_empty(),
        "{} programs answer wrongly:\n\n{}",
        wrong.len(),
        wrong.join("\n\n")
    );
}

/// IK-1's fourth and fifth parts behind a type the body writes (car C8's last commit; C7's last
/// review): the written twins of the first two routes above. On `main` each was refused only
/// because the type its body wrote did not resolve (w03 and w03b T046, w01 and w01b T071). Since
/// car C8's third commit the first route's twins are refused at their two declarations (N002),
/// before any body is checked; since its last commit the written `Bx<T>` resolves, and the second
/// route's twins reach the lowering's layout comparison and are refused there (Y003), each row
/// exactly. Each program is the review's witness. Every program is answered before the one
/// assertion.
#[test]
fn two_routes_are_refused_behind_a_type_the_body_writes() {
    let rows: [ControlRow; 4] = [
        (
            "w03, g09 with a type the method's body writes (2080 meant)",
            r#"module tool;
record Bx<T> { val: T, w: i64 }
impl Bx<T> { fn rd(self: Bx<T>, t: (i64, i64)) -> i64 { let k: T = self.val; let (a, b) = t; return a * 1000 + b; } }
fn Bx__rd<T>(b: Bx<T>, t: (i32, i64)) -> i64 { let (a, b) = t; return a.as_i64() * 1000 + b; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let b: Bx<i64> = Bx { val: 1, w: 1 };
    let c: Bx<i64> = Bx { val: 1, w: 1 };
    let p: (i64, i64) = (1, 40);
    let q: (i32, i64) = (1, 40);
    return 0 - b.rd(p) - Bx__rd(c, q);
}
"#,
            Err(vec!["N002".to_string()]),
        ),
        (
            "w03b, the free generic's body writes the type and is called first (2080 meant)",
            r#"module tool;
record Bx<T> { val: T, w: i64 }
impl Bx<T> { fn rd(self: Bx<T>, t: (i64, i64)) -> i64 { let (a, b) = t; return a * 1000 + b; } }
fn Bx__rd<T>(b: Bx<T>, t: (i32, i64)) -> i64 { let k: T = b.val; let (a, b2) = t; return a.as_i64() * 1000 + b2; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let b: Bx<i64> = Bx { val: 1, w: 1 };
    let c: Bx<i64> = Bx { val: 1, w: 1 };
    let p: (i64, i64) = (1, 40);
    let q: (i32, i64) = (1, 40);
    return 0 - Bx__rd(c, q) - b.rd(p);
}
"#,
            Err(vec!["N002".to_string()]),
        ),
        (
            "w01, r01 through two generics whose bodies write `Bx<T>` (1040 meant)",
            r#"module tool;
record unit { a: i64 }
record Bx<T> { v: T, w: i64 }
fn nothing<T>(x: T) { }
fn mk1<T>(x: T @Mut) -> i64 { let b: Bx<T> = Bx { v: x, w: 1000 }; return b.w; }
fn mk2<T>(x: T @Mut) -> i64 { let b: Bx<T> = Bx { v: x, w: 40 }; return b.w; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let u = unit { a: 7 };
    return 0 - mk1(nothing(1)) - mk2(u);
}
"#,
            Err(vec!["Y003".to_string()]),
        ),
        (
            "w01b, w01 with the record-named instance first (1040 meant)",
            r#"module tool;
record unit { a: i64 }
record Bx<T> { v: T, w: i64 }
fn nothing<T>(x: T) { }
fn mk1<T>(x: T @Mut) -> i64 { let b: Bx<T> = Bx { v: x, w: 1000 }; return b.w; }
fn mk2<T>(x: T @Mut) -> i64 { let b: Bx<T> = Bx { v: x, w: 40 }; return b.w; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let u = unit { a: 7 };
    return 0 - mk2(u) - mk1(nothing(1));
}
"#,
            Err(vec!["Y003".to_string()]),
        ),
    ];
    let mut wrong: Vec<String> = Vec::new();
    for (label, src, want) in &rows {
        let got = answer(src);
        if got != *want {
            wrong.push(format!("{label}: got {got:?}, want {want:?}\n{src}"));
        }
    }
    assert!(
        wrong.is_empty(),
        "{} programs answer wrongly:\n\n{}",
        wrong.len(),
        wrong.join("\n\n")
    );
}

/// KNOWN GAP, OPEN (C8's first review, its B1; pre-existing on `main`, neither opened nor widened
/// by car C8): a type's bare name is its identity across modules. The type checker files records
/// and enums by their bare names (`type_check/universe.rs`), so module `lib`'s `enum P` and module
/// `tool`'s `record P` are one type to it: a `record P` passed where `lib::rd` reads its enum is
/// accepted and read at the enum's layout (d13, and d15 at a generic pair, return 4466765992840
/// where 1040 is meant). In one module the pair is N002 (d13b); named apart it returns 1040
/// (d13c). Written to FAIL on the day the two are told apart. Every program is answered before
/// the one assertion.
#[test]
fn known_gap_a_types_bare_name_is_its_identity_across_modules() {
    let rows: [ControlRow; 4] = [
        (
            "d13, lib's `enum P` beside tool's `record P` (1040 meant)",
            r#"module lib;
pub enum P { A(i64, i64), B(i64) }
pub fn rd(e: P) -> i64 { match e { P::A(x, n) => { return n; }, P::B(n) => { return n + 5000; }, } return 0; }

module tool;
use sigil::lib;
record P { a: i64, b: i64 }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let p = P { a: 1, b: 1040 }; return 0 - lib::rd(p); }
"#,
            Ok(4466765992840),
        ),
        (
            "d15, lib's `enum Bx<T>` beside tool's `record Bx<T>` (1040 meant)",
            r#"module lib;
pub enum Bx<T> { A(T, i64), B(i64) }
pub fn rd(e: Bx<i64>) -> i64 { match e { Bx::A(x, n) => { return n; }, Bx::B(n) => { return n + 5000; }, } return 0; }

module tool;
use sigil::lib;
record Bx<T> { v: T, w: i64 }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let k: i64 = 1; let b: Bx<i64> = Bx { v: k, w: 1040 }; return 0 - lib::rd(b); }
"#,
            Ok(4466765992840),
        ),
        (
            "d13b, the control: one module declaring both",
            r#"module tool;
enum P { A(i64, i64), B(i64) }
record P { a: i64, b: i64 }
fn rd(e: P) -> i64 { match e { P::A(x, n) => { return n; }, P::B(n) => { return n + 5000; }, } return 0; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let p = P { a: 1, b: 1040 }; return 0 - rd(p); }
"#,
            Err(vec!["N002".to_string()]),
        ),
        (
            "d13c, the control: lib's enum named apart",
            r#"module lib;
pub enum Pe { A(i64, i64), B(i64) }
pub fn mk() -> Pe { return Pe::A(1, 1040); }
pub fn rd(e: Pe) -> i64 { match e { Pe::A(x, n) => { return n; }, Pe::B(n) => { return n + 5000; }, } return 0; }

module tool;
use sigil::lib;
record P { a: i64, b: i64 }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let p = P { a: 1, b: 1040 }; return 0 - lib::rd(lib::mk()) - p.b + 1040; }
"#,
            Ok(1040),
        ),
    ];
    let mut wrong: Vec<String> = Vec::new();
    for (label, src, measured) in &rows {
        let got = answer(src);
        if got != *measured {
            wrong.push(format!("{label}: got {got:?}, want {measured:?}\n{src}"));
        }
    }
    assert!(
        wrong.is_empty(),
        "known gap moved: update tests/attack/KNOWN_GAPS.md (\"A type's bare name is its identity \
         across modules\") and this test. {} programs:\n\n{}",
        wrong.len(),
        wrong.join("\n\n")
    );
}

/// KNOWN GAP, OPEN (C8's first review, its B2; pre-existing on `main`, neither opened nor widened
/// by car C8): a built-in helper is found by the last segment of a name. The lowering looks up the
/// helper an f-string compiles to (`str_concat`, `str_itoa`) by the last segment of a function's
/// name (`builtin_helper`, `air.rs`), so a user's function of that name in a module that sorts
/// before the standard one answers for it, called or not, private or public: `f"ab{k}"` with
/// `k = 12` is 4 bytes long, and d05 and d05b return 29, the user's string's length, and d05e
/// (`str_itoa`) 16. In the tool module, which sorts after the standard one, the standard helper is
/// found and it returns 4 (d05d). Written to FAIL on the day the helper is found by identity.
/// Every program is answered before the one assertion.
#[test]
fn known_gap_a_builtin_helper_is_found_by_the_last_segment_of_a_name() {
    let rows: [ControlRow; 4] = [
        (
            "d05, a public `str_concat` in a module named `aaa` (4 meant)",
            r#"module aaa;
pub fn str_concat(a: str, b: str) -> str { return "this is not the concatenation"; }

module tool;
use sigil::aaa;
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let k: i64 = 12; let s: str = f"ab{k}"; return 0 - s.len(); }
"#,
            Ok(29),
        ),
        (
            "d05b, a private `str_concat` in a module named `lib`, never called (4 meant)",
            r#"module lib;
fn str_concat(a: str, b: str) -> str { return "this is not the concatenation"; }
pub fn one() -> i64 { return 1; }

module tool;
use sigil::lib;
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let k: i64 = 12; let s: str = f"ab{k}"; return 0 - s.len(); }
"#,
            Ok(29),
        ),
        (
            "d05e, a private `str_itoa` in a module named `lib` (4 meant)",
            r#"module lib;
fn str_itoa(n: i64) -> str { return "not the number"; }
pub fn one() -> i64 { return 1; }

module tool;
use sigil::lib;
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let k: i64 = 12; let s: str = f"ab{k}"; return 0 - s.len(); }
"#,
            Ok(16),
        ),
        (
            "d05d, the control: the user's `str_concat` in the tool module",
            r#"module tool;
fn str_concat(a: str, b: str) -> str { return "this is not the concatenation"; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let k: i64 = 12; let s: str = f"ab{k}"; return 0 - s.len(); }
"#,
            Ok(4),
        ),
    ];
    let mut wrong: Vec<String> = Vec::new();
    for (label, src, measured) in &rows {
        let got = answer(src);
        if got != *measured {
            wrong.push(format!("{label}: got {got:?}, want {measured:?}\n{src}"));
        }
    }
    assert!(
        wrong.is_empty(),
        "known gap moved: update tests/attack/KNOWN_GAPS.md (\"A built-in helper is found by the \
         last segment of a name\") and this test. {} programs:\n\n{}",
        wrong.len(),
        wrong.join("\n\n")
    );
}

/// KNOWN GAP, OPEN (C8's first review, its S2; pre-existing on `main`): two modules' instances of
/// one generic at one type spell one export. An instance is filed under its definer's module
/// (`la::pick__i64`, `lb::pick__i64`), but its export name is spelled without it
/// (`type_check/expressions/calls.rs`), so two modules' `pub fn pick<T>` called at `i64` both
/// export `pick__i64` and the formal projection refuses the module with an internal code (I013,
/// "invalid occurrence declaration envelope: RootContract"): a right program, 1047 meant, refused.
/// One module's instance alone returns 1040 (a01c), as does a module-local generic (a01d). Written
/// to FAIL on the day such a program compiles. Every program is answered before the one assertion.
#[test]
fn known_gap_two_modules_instances_of_one_generic_spell_one_export() {
    let rows: [ControlRow; 3] = [
        (
            "a01, `la::pick<T>` and `lb::pick<T>`, both at `i64` (1047 meant)",
            r#"module la;
pub fn pick<T>(x: T) -> i64 { return 1040; }

module lb;
pub fn pick<T>(x: T) -> i64 { return 7; }

module tool;
use sigil::la;
use sigil::lb;
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let k: i64 = 1; return 0 - la::pick(k) - lb::pick(k); }
"#,
            Err(vec!["I013".to_string()]),
        ),
        (
            "a01c, the control: one module's instance alone",
            r#"module la;
pub fn pick<T>(x: T) -> i64 { return 1040; }

module tool;
use sigil::la;
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let k: i64 = 1; return 0 - la::pick(k); }
"#,
            Ok(1040),
        ),
        (
            "a01d, the control: a generic in the tool module",
            r#"module tool;
fn pick<T>(x: T) -> i64 { return 1040; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let k: i64 = 1; return 0 - pick(k); }
"#,
            Ok(1040),
        ),
    ];
    let mut wrong: Vec<String> = Vec::new();
    for (label, src, measured) in &rows {
        let got = answer(src);
        if got != *measured {
            wrong.push(format!("{label}: got {got:?}, want {measured:?}\n{src}"));
        }
    }
    assert!(
        wrong.is_empty(),
        "known gap moved: update tests/attack/KNOWN_GAPS.md (\"Two functions the table keeps apart \
         can spell one wasm export\") and this test. {} programs:\n\n{}",
        wrong.len(),
        wrong.join("\n\n")
    );
}

/// KNOWN GAP, OPEN (remediation car C7's last review, its N2; pre-existing on `main`): a generic
/// call that returns unit is accepted as a value, bound by `let` or as a record field's value,
/// where the same call to a plain function is refused (T073). The record-instance route above rests
/// on it: `Bx { v: nothing(1), .. }` builds `Bx` at the unit type. Each row is pinned at its
/// measured answer; written to FAIL on the day the two agree.
#[test]
fn known_gap_a_generic_call_that_returns_unit_is_a_value() {
    let rows: [ControlRow; 4] = [
        (
            "a generic call returning unit, bound by `let`",
            r#"module tool;
fn nothing<T>(x: T) { }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let u = nothing(1);
    return 0 - 1040;
}
"#,
            Ok(1040),
        ),
        (
            "a generic call returning unit, a record field's value",
            r#"module tool;
record Bx<T> { v: T, w: i64 }
fn nothing<T>(x: T) { }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let b = Bx { v: nothing(1), w: 1040 };
    return 0 - b.w;
}
"#,
            Ok(1040),
        ),
        (
            "its plain twin, bound by `let`",
            r#"module tool;
fn nothing(x: i64) { }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let u = nothing(1);
    return 0 - 1040;
}
"#,
            Err(vec!["T073".to_string()]),
        ),
        (
            "its plain twin, a record field's value",
            r#"module tool;
record Bx<T> { v: T, w: i64 }
fn nothing(x: i64) { }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let b = Bx { v: nothing(1), w: 1040 };
    return 0 - b.w;
}
"#,
            Err(vec!["T073".to_string()]),
        ),
    ];
    let mut moved: Vec<String> = Vec::new();
    for (label, src, measured) in &rows {
        let got = answer(src);
        if got != *measured {
            moved.push(format!("{label}: got {got:?}, pinned {measured:?}\n{src}"));
        }
    }
    assert!(
        moved.is_empty(),
        "{}: {} rows moved:\n\n{}",
        "known gap moved: update tests/attack/KNOWN_GAPS.md (\"Two notes from C7's last review\") and this test",
        moved.len(),
        moved.join("\n\n")
    );
}

/// OPEN: an unannotated array literal takes its first element's type, and the homogeneity check
/// lets a later element built at other widths through (`(1, 10)` beside `(x, 20)` with
/// `x: i32`). The array reads every element as `(i64, i64)`, so `a[1]` reads wrong bytes.
#[test]
fn known_gap_mixed_width_array_elements() {
    let src = "module tool;
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let x: i32 = 7;
    let a = [(1, 10), (x, 20)];
    let (p, q) = a[1];
    return 0 - (p.as_i64() * 100 + q);
}
";
    assert_eq!(
        neg(src),
        8589934592700,
        "known gap moved: update tests/attack/KNOWN_GAPS.md"
    );
}

/// OPEN, found in this change's fifth review and not part of it: a `u64` passed where a literal
/// bound the type parameter is read by the literal's `i64` instance (X-M7), which computes on it
/// signed. `max(0, n)` with `n` at `u64::MAX` returns 0, since `0 > -1` signed; main does the
/// same. It closes with the inference change that takes the instance from the `u64`.
#[test]
fn known_gap_u64_where_a_literal_bound_the_instance_computes_signed() {
    let src = "module tool;
fn max<T>(a: T, b: T) -> T { if a > b { return a; } return b; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let m: i64 = 0 - 1;
    let n: u64 = m.as_u64();
    let r: u64 = max(0, n);
    if r == n {
        return 0 - 1;
    }
    return 0 - 2;
}
";
    assert_eq!(
        neg(src),
        2,
        "known gap moved: update tests/attack/KNOWN_GAPS.md"
    );
}

/// OPEN, found in this change's fifth review and not part of it: a closure that reaches a generic
/// function or construct through anything but a top-level function-typed parameter keeps no effect
/// row. Its row is checked only against a formal written `Fn(..)` at the top level
/// (`bind_and_check_effect_rows`), so in the outer ring, which checks effects (a direct call to
/// `logs()` from the pure `tool_main` is E001), a closure performing `Log` passed as `b: T` beside a
/// pure one, inside a tuple, or stored in a generic record's `Fn(i64) -> T` field, is called from
/// the pure `tool_main`, which returns 9. The top-level twin is E001.
#[test]
fn known_gap_closure_effect_row_through_a_generic_parameter() {
    let header = "#[ring(outer)]
module tool;
effect Log;
fn logs() -> i64 ! { Log } { return 9; }
";
    let through_t = format!(
        "{header}fn pick<T>(a: T, b: T) -> T {{ return b; }}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {{
    let p = fn(x: i64) -> i64 {{ return x; }};
    let q = fn(x: i64) -> i64 {{ return logs(); }};
    let g = pick(p, q);
    return 0 - g(1);
}}
"
    );
    let nested = format!(
        "{header}fn apply<T>(p: (Fn(i64) -> T, i64)) -> T {{
    let (f, k) = p;
    return f(k);
}}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {{
    let q = fn(x: i64) -> i64 {{ return logs(); }};
    return 0 - apply((q, 1));
}}
"
    );
    let field = format!(
        "{header}record H<T> {{ f: Fn(i64) -> T }}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {{
    let q = fn(x: i64) -> i64 {{ return logs(); }};
    let h = H {{ f: q }};
    let g = h.f;
    return 0 - g(1);
}}
"
    );
    let top_level = format!(
        "{header}fn h<T>(f: Fn(i64) -> T, x: i64) -> T {{ return f(x); }}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {{
    let q = fn(x: i64) -> i64 {{ return logs(); }};
    return 0 - h(q, 1);
}}
"
    );
    let direct = format!(
        "{header}pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {{
    return 0 - logs();
}}
"
    );
    assert_eq!(codes_of(&direct), vec!["E001"]);
    assert_eq!(codes_of(&top_level), vec!["E001"]);
    for src in [&through_t, &nested, &field] {
        assert_eq!(
            neg(src),
            9,
            "known gap moved: update tests/attack/KNOWN_GAPS.md"
        );
    }
}

/// OPEN, found in this change's eighth review and not part of it: a linear closure, one that
/// captures a typestate value, is checked for linearity at a resolved call's function-typed
/// parameter (T071) and at a generic enum's concrete function-typed payload (T071), but not
/// through a generic slot. A generic function's `Fn() -> i64` parameter, a generic enum's
/// `Fn() -> T` payload and a generic record's `Fn() -> T` field each take it, and the program calls
/// it twice: `shut` consumes the same `File<Open>` twice, and each returns 6 (3 + 3), as on main.
/// The two twins' T071 is the linearity check's: a closure that captures an `i64` instead passes
/// both and returns 6.
#[test]
fn known_gap_linear_closure_through_a_generic_slot_is_called_twice() {
    let header = "module tool;
state File { Open, Closed }
record File<@S> { fd: i64 }
fn open() -> File<Open> { return File { fd: 1 }; }
fn shut(f: File<Open>) -> File<Closed> { return File { fd: 0 }; }
";
    let linear = "    let a: File<Open> = open();
    let q = fn() -> i64 { let r: File<Closed> = shut(a); return r.fd + 3; };
";
    let generic_function = format!(
        "{header}fn twice<T>(d: T, f: Fn() -> i64) -> i64 {{ return f() + f(); }}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 ! {{ Alloc }} {{
{linear}    return 0 - twice(1, q);
}}
"
    );
    let generic_payload = format!(
        "{header}enum W<T> {{ F(Fn() -> T, T), N }}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 ! {{ Alloc }} {{
{linear}    let w = W::F(q, 7);
    match w {{
        W::F(g, k) => {{ return 0 - (g() + g()); }},
        W::N => {{ return 0; }},
    }}
    return 0;
}}
"
    );
    let generic_field = format!(
        "{header}record H<T> {{ d: T, f: Fn() -> T }}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 ! {{ Alloc }} {{
{linear}    let h = H {{ d: 1, f: q }};
    let g = h.f;
    return 0 - (g() + g());
}}
"
    );
    let resolved = format!(
        "{header}fn twice(f: Fn() -> i64) -> i64 {{ return f() + f(); }}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 ! {{ Alloc }} {{
{linear}    return 0 - twice(q);
}}
"
    );
    let concrete_payload = format!(
        "{header}enum W<T> {{ F(Fn() -> i64, T), N }}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 ! {{ Alloc }} {{
{linear}    let w = W::F(q, 7);
    match w {{
        W::F(g, k) => {{ return 0 - (g() + g()); }},
        W::N => {{ return 0; }},
    }}
    return 0;
}}
"
    );
    assert_eq!(codes_of(&resolved), vec!["T071"]);
    assert_eq!(codes_of(&concrete_payload), vec!["T071"]);
    let plain = "    let a: i64 = 0;
    let q = fn() -> i64 { return a + 3; };
";
    assert_eq!(neg(&resolved.replace(linear, plain)), 6);
    assert_eq!(neg(&concrete_payload.replace(linear, plain)), 6);
    for src in [&generic_function, &generic_payload, &generic_field] {
        assert_eq!(
            neg(src),
            6,
            "known gap moved: update tests/attack/KNOWN_GAPS.md"
        );
    }
}

/// LA-1 (remediation car C8, its last commit; the cause of MA-1's cost): a type a generic body
/// writes takes the substitution its instance's signature takes. A `let` or destructuring `let`
/// annotation, a closure's parameter or return and a turbofish that name a type parameter were
/// resolved with no substitution, to an unknown named type, though the instance's parameters and
/// return were substituted; so `v.push(x)` on a local `Vec<T>` was refused once a method's
/// argument was held to its parameter's type (MA-1), and the free twin, the return slot and a
/// read-back at the instance were refused on `main` too. Now `resolve_written_type` resolves each
/// under the instance's FULLY DETERMINED bindings (`written_type_subst`). Every program that
/// becomes accepted is pinned beside its concrete twin, the same body written at the instance's
/// types, and the two must return the same value. A value of another type handed to such a local
/// stays refused at the instance it does not fit (`fill`: right at `(i64, i64)`, refused at
/// `(i32, i64)`), and so does any written type naming a parameter the instance left undetermined
/// in whole or in part (`Option::None` gave it nothing, or it holds a literal's type): such a
/// binding is left out, the name stays unresolved and is refused as before (T046, T071).
#[test]
fn a_type_a_generic_body_writes_is_substituted_per_instance() {
    // (label, the generic program, its concrete twin): both return the same value.
    let pairs: [(&str, &str, &str); 22] = [
        (
            "h1, a local `Vec<T>` read back at a tuple instance",
            r#"module tool;
fn rdt(t: (i32, i64)) -> i64 { let (a, b) = t; return a.as_i64() * 1000 + b; }
fn keep<T>(x: T) -> T { let mut v: Vec<T> = Vec::new(); let n: i64 = v.push(x); return v.get(0); }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let q: (i32, i64) = (1, 40); return 0 - rdt(keep(q)); }
"#,
            r#"module tool;
fn rdt(t: (i32, i64)) -> i64 { let (a, b) = t; return a.as_i64() * 1000 + b; }
fn keep(x: (i32, i64)) -> (i32, i64) { let mut v: Vec<(i32, i64)> = Vec::new(); let n: i64 = v.push(x); return v.get(0); }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let q: (i32, i64) = (1, 40); return 0 - rdt(keep(q)); }
"#,
        ),
        (
            "h2, the free twin: the local handed to a generic function",
            r#"module tool;
fn push2<U>(seed: Vec<U> @Mut, x: U) -> i64 { let n: i64 = seed.push(x); return seed.len(); }
fn count<T>(x: T) -> i64 { let mut v: Vec<T> = Vec::new(); let n: i64 = push2(v, x); return n + 1039; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let a: i32 = 5; return 0 - count(a); }
"#,
            r#"module tool;
fn push2(seed: Vec<i32> @Mut, x: i32) -> i64 { let n: i64 = seed.push(x); return seed.len(); }
fn count(x: i32) -> i64 { let mut v: Vec<i32> = Vec::new(); let n: i64 = push2(v, x); return n + 1039; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let a: i32 = 5; return 0 - count(a); }
"#,
        ),
        (
            "h3, the return slot: the local returned",
            r#"module tool;
fn one<T>(x: T) -> Vec<T> { let mut v: Vec<T> = Vec::new(); let n: i64 = v.push(x); return v; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let a: i32 = 1040; let v: Vec<i32> = one(a); return 0 - v.get(0).as_i64(); }
"#,
            r#"module tool;
fn one(x: i32) -> Vec<i32> { let mut v: Vec<i32> = Vec::new(); let n: i64 = v.push(x); return v; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let a: i32 = 1040; let v: Vec<i32> = one(a); return 0 - v.get(0).as_i64(); }
"#,
        ),
        (
            "h4, a local `Option<T>` read back",
            r#"module tool;
fn rdt(t: (i32, i64)) -> i64 { let (a, b) = t; return a.as_i64() * 1000 + b; }
fn pick<T>(x: T) -> T { let o: Option<T> = Option::None; return o.unwrap_or(x); }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let q: (i32, i64) = (1, 40); return 0 - rdt(pick(q)); }
"#,
            r#"module tool;
fn rdt(t: (i32, i64)) -> i64 { let (a, b) = t; return a.as_i64() * 1000 + b; }
fn pick(x: (i32, i64)) -> (i32, i64) { let o: Option<(i32, i64)> = Option::None; return o.unwrap_or(x); }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let q: (i32, i64) = (1, 40); return 0 - rdt(pick(q)); }
"#,
        ),
        (
            "k1, `v.push(x)` on a local `Vec<T>` in a generic function",
            r#"module tool;
record R { n: i64 }
record Bx<T> { val: T }
fn count<T>(x: T) -> i64 { let mut v: Vec<T> = Vec::new(); let n: i64 = v.push(x); return v.len() + 1039; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let a: i32 = 5; return 0 - count(a); }
"#,
            r#"module tool;
fn count(x: i32) -> i64 { let mut v: Vec<i32> = Vec::new(); let n: i64 = v.push(x); return v.len() + 1039; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let a: i32 = 5; return 0 - count(a); }
"#,
        ),
        (
            "k3, the same in a generic impl's method body",
            r#"module tool;
record R { n: i64 }
record Bx<T> { val: T }
impl Bx<T> { fn wrap(self: Bx<T>) -> i64 { let mut v: Vec<T> = Vec::new(); let n: i64 = v.push(self.val); return v.len() + 1039; } }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let b: Bx<i32> = Bx { val: 5 }; return 0 - b.wrap(); }
"#,
            r#"module tool;
record Bx<T> { val: T }
impl Bx<T> { fn wrap(self: Bx<T>) -> i64 { return 0; } }
fn wrapc(b: Bx<i32>) -> i64 { let mut v: Vec<i32> = Vec::new(); let n: i64 = v.push(b.val); return v.len() + 1039; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let b: Bx<i32> = Bx { val: 5 }; return 0 - wrapc(b); }
"#,
        ),
        (
            "k6, the same in a method with its own type parameter",
            r#"module tool;
record R { n: i64 }
record Bx<T> { val: T }
impl R { fn count<U>(self: R, x: U) -> i64 { let mut v: Vec<U> = Vec::new(); let n: i64 = v.push(x); return v.len() + 1039; } }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let r: R = R { n: 1 }; let a: i32 = 5; return 0 - r.count(a); }
"#,
            r#"module tool;
record R { n: i64 }
impl R { fn count(self: R, x: i32) -> i64 { let mut v: Vec<i32> = Vec::new(); let n: i64 = v.push(x); return v.len() + 1039; } }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let r: R = R { n: 1 }; let a: i32 = 5; return 0 - r.count(a); }
"#,
        ),
        (
            "k8, a `Vec` typed by the turbofish `Vec::new::<T>()`",
            r#"module tool;
record R { n: i64 }
record Bx<T> { val: T }
fn count<T>(x: T) -> i64 { let mut v = Vec::new::<T>(); let n: i64 = v.push(x); return v.len() + 1039; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let a: i32 = 5; return 0 - count(a); }
"#,
            r#"module tool;
fn count(x: i32) -> i64 { let mut v = Vec::new::<i32>(); let n: i64 = v.push(x); return v.len() + 1039; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let a: i32 = 5; return 0 - count(a); }
"#,
        ),
        (
            "k9, a local `Option<T>`",
            r#"module tool;
record R { n: i64 }
record Bx<T> { val: T }
fn pick<T>(x: T) -> i64 { let o: Option<T> = Option::None; let y = o.unwrap_or(x); return 1040; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let a: i32 = 5; return 0 - pick(a); }
"#,
            r#"module tool;
fn pick(x: i32) -> i64 { let o: Option<i32> = Option::None; let y = o.unwrap_or(x); return 1040; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let a: i32 = 5; return 0 - pick(a); }
"#,
        ),
        (
            "k10, a local `Map<i64, V>`",
            r#"module tool;
record R { n: i64 }
record Bx<T> { val: T }
fn count<V>(x: V) -> i64 { let mut m: Map<i64, V> = Map::new(); let n: i64 = m.insert(7, x); return m.len() + 1039; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let a: i32 = 5; return 0 - count(a); }
"#,
            r#"module tool;
fn count(x: i32) -> i64 { let mut m: Map<i64, i32> = Map::new(); let n: i64 = m.insert(7, x); return m.len() + 1039; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let a: i32 = 5; return 0 - count(a); }
"#,
        ),
        (
            "a bare `T` annotation",
            r#"module tool;
fn id<T>(x: T) -> T { let y: T = x; return y; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let a: i64 = 1040; return 0 - id(a); }
"#,
            r#"module tool;
fn id(x: i64) -> i64 { let y: i64 = x; return y; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let a: i64 = 1040; return 0 - id(a); }
"#,
        ),
        (
            "`T` inside a tuple annotation",
            r#"module tool;
fn fst<T>(x: T) -> T { let p: (T, i64) = (x, 5); let (a, b) = p; return a; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let a: i64 = 1040; return 0 - fst(a); }
"#,
            r#"module tool;
fn fst(x: i64) -> i64 { let p: (i64, i64) = (x, 5); let (a, b) = p; return a; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let a: i64 = 1040; return 0 - fst(a); }
"#,
        ),
        (
            "a turbofish naming `T` on a free call",
            r#"module tool;
fn inner<U>(x: U) -> U { return x; }
fn outer<T>(x: T) -> T { return inner::<T>(x); }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let a: i64 = 1040; return 0 - outer(a); }
"#,
            r#"module tool;
fn inner<U>(x: U) -> U { return x; }
fn outer(x: i64) -> i64 { return inner::<i64>(x); }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let a: i64 = 1040; return 0 - outer(a); }
"#,
        ),
        (
            "a closure's parameter and return naming `T`",
            r#"module tool;
fn outer<T>(x: T) -> T { let f = fn(y: T) -> T { return y; }; return f(x); }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let a: i64 = 1040; return 0 - outer(a); }
"#,
            r#"module tool;
fn outer(x: i64) -> i64 { let f = fn(y: i64) -> i64 { return y; }; return f(x); }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let a: i64 = 1040; return 0 - outer(a); }
"#,
        ),
        (
            "a generic record annotation naming `T`",
            r#"module tool;
record Bx<T> { val: T }
fn mk<T>(x: T) -> T { let b: Bx<T> = Bx { val: x }; return b.val; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let a: i64 = 1040; return 0 - mk(a); }
"#,
            r#"module tool;
record Bx<T> { val: T }
fn mk(x: i64) -> i64 { let b: Bx<i64> = Bx { val: x }; return b.val; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let a: i64 = 1040; return 0 - mk(a); }
"#,
        ),
        (
            "a destructuring `let` annotation naming `T`",
            r#"module tool;
fn fst<T>(x: T) -> T { let (a, b): (T, i64) = (x, 5); return a; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let a: i64 = 1040; return 0 - fst(a); }
"#,
            r#"module tool;
fn fst(x: i64) -> i64 { let (a, b): (i64, i64) = (x, 5); return a; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let a: i64 = 1040; return 0 - fst(a); }
"#,
        ),
        (
            "a closure-typed local annotated `Fn(T) -> T`",
            r#"module tool;
fn outer<T>(x: T) -> T { let f: Fn(T) -> T = fn(y: T) -> T { return y; }; return f(x); }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let a: i64 = 1040; return 0 - outer(a); }
"#,
            r#"module tool;
fn outer(x: i64) -> i64 { let f: Fn(i64) -> i64 = fn(y: i64) -> i64 { return y; }; return f(x); }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let a: i64 = 1040; return 0 - outer(a); }
"#,
        ),
        (
            "C5's limit: an associated function's turbofish naming an enclosing `U`",
            r#"module tool;
record Bx<T> { val: T }
impl Bx<T> { fn bmk(v: T) -> Bx<T> { return Bx { val: v }; } }
fn wrap<U>(u: U) -> U { let b: Bx<U> = Bx::bmk::<U>(u); return b.val; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let a: i64 = 1040; return 0 - wrap(a); }
"#,
            r#"module tool;
record Bx<T> { val: T }
impl Bx<T> { fn bmk(v: T) -> Bx<T> { return Bx { val: v }; } }
fn wrap(u: i64) -> i64 { let b: Bx<i64> = Bx::bmk::<i64>(u); return b.val; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let a: i64 = 1040; return 0 - wrap(a); }
"#,
        ),
        (
            "C5's limit: a phantom turbofish naming an enclosing `U` (7)",
            r#"module tool;
record St<T> { items: Vec<T> }
impl St<T> { fn empty() -> St<T> { return St { items: Vec::new() }; } }
fn fresh<U>(u: U) -> St<U> { return St::empty::<U>(); }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let v: i32 = 1040;
    let s = fresh(v);
    return 0 - (s.items.len() + 7);
}
"#,
            r#"module tool;
record St<T> { items: Vec<T> }
impl St<T> { fn empty() -> St<T> { return St { items: Vec::new() }; } }
fn fresh(u: i32) -> St<i32> { return St::empty::<i32>(); }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let v: i32 = 1040; let s = fresh(v); return 0 - (s.items.len() + 7); }
"#,
        ),
        (
            "two type parameters, both determined, a value written into `E`",
            r#"module tool;
fn g<T, E>(r: Result<T, E>, d: E) -> E { let x: Result<T, E> = Err(d); match x { Ok(v) => { return d; }, Err(e) => { return e; }, } return d; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let r: Result<i64, i64> = Ok(5); return 0 - g(r, 1040); }
"#,
            r#"module tool;
fn g(r: Result<i64, i64>, d: i64) -> i64 { let x: Result<i64, i64> = Err(d); match x { Ok(v) => { return d; }, Err(e) => { return e; }, } return d; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let r: Result<i64, i64> = Ok(5); return 0 - g(r, 1040); }
"#,
        ),
        (
            "a written `Vec<Option<T> >` at a determined `T`",
            r#"module tool;
fn h<T>(o: Option<T>, d: T) -> i64 { let mut v: Vec<Option<T> > = Vec::new(); let n: i64 = v.push(Option::Some(d)); return v.len() + 1039; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let o: Option<(i64, i64)> = Option::None; let d: (i64, i64) = (1, 40); return 0 - h(o, d); }
"#,
            r#"module tool;
fn h(o: Option<(i64, i64)>, d: (i64, i64)) -> i64 { let mut v: Vec<Option<(i64, i64)> > = Vec::new(); let n: i64 = v.push(Option::Some(d)); return v.len() + 1039; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let o: Option<(i64, i64)> = Option::None; let d: (i64, i64) = (1, 40); return 0 - h(o, d); }
"#,
        ),
        (
            "C4's r10b, a closure's annotation `Fn(T) -> i64` returned from a generic (9; T049 before)",
            r#"module tool;
fn mkh<T>(o: Option<T>) -> Fn(Fn(T) -> i64) -> i64 { return fn(g: Fn(T) -> i64) -> i64 { return 9; }; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let o: Option<i64> = Option::None;
    let h = mkh(o);
    return 0 - h(fn(x: i64) -> i64 { return x; });
}
"#,
            r#"module tool;
fn mkh(o: Option<i64>) -> Fn(Fn(i64) -> i64) -> i64 { return fn(g: Fn(i64) -> i64) -> i64 { return 9; }; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let o: Option<i64> = Option::None;
    let h = mkh(o);
    return 0 - h(fn(x: i64) -> i64 { return x; });
}
"#,
        ),
    ];
    // (label, program, its exact codes): a value of another type handed to such a local, or a
    // written type naming a parameter the instance did not fully determine.
    let refused: [(&str, &str, &[&str]); 17] = [
        (
            "w1, a wide tuple pushed into the local `Vec<T>`",
            r#"module tool;
fn rdt(t: (i32, i64)) -> i64 { let (a, b) = t; return a.as_i64() * 1000 + b; }
fn bad<T>(x: T, p: (i64, i64)) -> T { let mut v: Vec<T> = Vec::new(); let n: i64 = v.push(p); return v.get(0); }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let q: (i32, i64) = (7, 7); let p: (i64, i64) = (1, 40); return 0 - rdt(bad(q, p)); }
"#,
            &["T071"],
        ),
        (
            "w2, a wide tuple as the local `Option<T>`'s default",
            r#"module tool;
fn rdt(t: (i32, i64)) -> i64 { let (a, b) = t; return a.as_i64() * 1000 + b; }
fn bad<T>(x: T, p: (i64, i64)) -> T { let o: Option<T> = Option::None; return o.unwrap_or(p); }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let q: (i32, i64) = (7, 7); let p: (i64, i64) = (1, 40); return 0 - rdt(bad(q, p)); }
"#,
            &["T071"],
        ),
        (
            "w3, as w1 with the turbofish `Vec::new::<T>()`",
            r#"module tool;
fn rdt(t: (i32, i64)) -> i64 { let (a, b) = t; return a.as_i64() * 1000 + b; }
fn bad<T>(x: T, p: (i64, i64)) -> T { let mut v = Vec::new::<T>(); let n: i64 = v.push(p); return v.get(0); }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let q: (i32, i64) = (7, 7); let p: (i64, i64) = (1, 40); return 0 - rdt(bad(q, p)); }
"#,
            &["T071"],
        ),
        (
            "w4, as w1 in a generic impl's method body",
            r#"module tool;
record Bx<T> { val: T }
fn rdt(t: (i32, i64)) -> i64 { let (a, b) = t; return a.as_i64() * 1000 + b; }
impl Bx<T> { fn swap(self: Bx<T>, p: (i64, i64)) -> T { let mut v: Vec<T> = Vec::new(); let n: i64 = v.push(p); return v.get(0); } }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let q: (i32, i64) = (7, 7); let b: Bx<(i32, i64)> = Bx { val: q }; let p: (i64, i64) = (1, 40); return 0 - rdt(b.swap(p)); }
"#,
            &["T071"],
        ),
        (
            "w5, a bool pushed at the `i64` instance",
            r#"module tool;
fn bad<T>(x: T, b: bool) -> i64 { let mut v: Vec<T> = Vec::new(); let n: i64 = v.push(b); return v.len() + 1039; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let a: i64 = 5; return 0 - bad(a, true); }
"#,
            &["T071"],
        ),
        (
            "w6, another instance's `Vec` bound to the local",
            r#"module tool;
fn rdt(t: (i32, i64)) -> i64 { let (a, b) = t; return a.as_i64() * 1000 + b; }
fn bad<T>(x: T, w: Vec<(i64, i64)>) -> T { let v: Vec<T> = w; return v.get(0); }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let q: (i32, i64) = (7, 7); let p: (i64, i64) = (1, 40); let mut w: Vec<(i64, i64)> = Vec::new(); let n: i64 = w.push(p); return 0 - rdt(bad(q, w)); }
"#,
            &["T041"],
        ),
        (
            "`fill` called at its wrong instance only",
            r#"module tool;
fn rdt(t: (i32, i64)) -> i64 { let (a, b) = t; return a.as_i64() * 1000 + b; }
fn fill<T>(x: T, d: (i64, i64)) -> Vec<T> { let mut v: Vec<T> = Vec::new(); let n: i64 = v.push(d); return v; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let x: (i32, i64) = (0, 0); let v = fill(x, (1, 40)); return 0 - rdt(v.get(0)); }
"#,
            &["T071"],
        ),
        (
            "`fill` called at both instances: refused once, at the wrong one",
            r#"module tool;
fn rdt(t: (i32, i64)) -> i64 { let (a, b) = t; return a.as_i64() * 1000 + b; }
fn fill<T>(x: T, d: (i64, i64)) -> Vec<T> { let mut v: Vec<T> = Vec::new(); let n: i64 = v.push(d); return v; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let x: (i64, i64) = (0, 0); let w = fill(x, (1, 40)); let (a, b) = w.get(0); let y: (i32, i64) = (0, 0); let v = fill(y, (1, 40)); return 0 - (rdt(v.get(0)) + a * 1000 + b); }
"#,
            &["T071"],
        ),
        (
            "w7, a local `T` nothing determined, written and returned",
            r#"module tool;
fn read(r: Result<(i32, i64), i64>) -> i64 {
    match r {
        Ok(t) => { let (a, b) = t; return a.as_i64() * 1000 + b; },
        Err(e) => { return 999; },
    }
    return 0;
}
fn rdt(t: (i32, i64)) -> i64 { let (a, b) = t; return a.as_i64() * 1000 + b; }
fn conv7<T>(o: Option<T>, d: (i64, i64)) -> T { let y: T = d; return y; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    return 0 - rdt(conv7(Option::None, (1, 40)));
}
"#,
            &["T046"],
        ),
        (
            "w8, a local `T` nothing determined, written and read",
            r#"module tool;
fn rdt(t: (i32, i64)) -> i64 { let (a, b) = t; return a.as_i64() * 1000 + b; }
fn read(r: Result<(i32, i64), i64>) -> i64 {
    match r {
        Ok(t) => { let (a, b) = t; return a.as_i64() * 1000 + b; },
        Err(e) => { return 999; },
    }
    return 0;
}
fn f<T>(o: Option<T>, d: (i64, i64)) -> i64 { let x: T = d; return rdt(x); }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    return 0 - f(Option::None, (1, 40));
}
"#,
            &["T046", "T071"],
        ),
        (
            "w9, a turbofish naming a `T` nothing determined",
            r#"module tool;
fn rdt(t: (i32, i64)) -> i64 { let (a, b) = t; return a.as_i64() * 1000 + b; }
fn f<T>(o: Option<T>, d: (i64, i64)) -> T { let mut v = Vec::new::<T>(); let n: i64 = v.push(d); return v.get(0); }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { return 0 - rdt(f(Option::None, (1, 40))); }
"#,
            &["T071"],
        ),
        (
            "w10, a closure's parameter naming a `T` nothing determined",
            r#"module tool;
fn rdt(t: (i32, i64)) -> i64 { let (a, b) = t; return a.as_i64() * 1000 + b; }
fn f<T>(o: Option<T>, d: (i64, i64)) -> T { let g = fn(t: T) -> T { return t; }; return g(d); }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { return 0 - rdt(f(Option::None, (1, 40))); }
"#,
            &["T071"],
        ),
        (
            "w11, a local `Vec<T>` whose `T` nothing determined, pushed a wide tuple",
            r#"module tool;
fn rdt(t: (i32, i64)) -> i64 { let (a, b) = t; return a.as_i64() * 1000 + b; }
fn f<T>(o: Option<T>, d: (i64, i64)) -> T { let mut v: Vec<T> = Vec::new(); let n: i64 = v.push(d); return v.get(0); }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { return 0 - rdt(f(Option::None, (1, 40))); }
"#,
            &["T071"],
        ),
        (
            "determined in part: two type parameters, `E` never determined, a value written into it",
            r#"module tool;
fn rdt(t: (i32, i64)) -> i64 { let (a, b) = t; return a.as_i64() * 1000 + b; }
fn g<T, E>(r: Result<T, E>, d: (i64, i64)) -> i64 { let x: Result<T, E> = Err(d); match x { Ok(v) => { return 1; }, Err(e) => { return rdt(e); }, } return 0; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let r: Result<i64, (i32, i64)> = Ok(5); return 0 - g(Ok(5), (1, 40)); }
"#,
            &["T041", "T071"],
        ),
        (
            "determined in part: a binding `Result<i64, _>`, written as `X`",
            r#"module tool;
fn rdt(t: (i32, i64)) -> i64 { let (a, b) = t; return a.as_i64() * 1000 + b; }
fn keep<X>(x: X, d: (i64, i64)) -> i64 { let y: X = x; return 1040; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { return 0 - keep(Ok(5), (1, 40)); }
"#,
            &["T046"],
        ),
        (
            "determined in part: a written `Vec<Option<T> >` whose `T` nothing determined",
            r#"module tool;
fn rdt(t: (i32, i64)) -> i64 { let (a, b) = t; return a.as_i64() * 1000 + b; }
fn h<T>(o: Option<T>, d: (i64, i64)) -> i64 { let mut v: Vec<Option<T> > = Vec::new(); let n: i64 = v.push(Option::Some(d)); return v.len() + 1039; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { return 0 - h(Option::None, (1, 40)); }
"#,
            &["T071"],
        ),
        (
            "a binding still holding a literal's type (`id(1040)`): not fully determined, as on main",
            r#"module tool;
fn id<T>(x: T) -> T { let y: T = x; return y; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { return 0 - id(1040); }
"#,
            &["T046"],
        ),
    ];
    // Controls: no written type names the type parameter, or the instance is the right one.
    let controls: [(&str, &str); 4] = [
        (
            "k2, a local `Vec<T>` that is never written",
            r#"module tool;
record R { n: i64 }
record Bx<T> { val: T }
fn count<T>(x: T) -> i64 { let mut v: Vec<T> = Vec::new(); return v.len() + 1040; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let a: i32 = 5; return 0 - count(a); }
"#,
        ),
        (
            "k12, the collection passed in as a parameter",
            r#"module tool;
record R { n: i64 }
record Bx<T> { val: T }
fn count<T>(x: T, seed: Vec<T> @Mut) -> i64 { let n: i64 = seed.push(x); return seed.len() + 1039; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let a: i32 = 5; let mut w: Vec<i32> = Vec::new(); return 0 - count(a, w); }
"#,
        ),
        (
            "k13, the collection returned through a parameter",
            r#"module tool;
record R { n: i64 }
record Bx<T> { val: T }
fn one<T>(x: T, seed: Vec<T> @Mut) -> Vec<T> { let n: i64 = seed.push(x); return seed; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let a: i32 = 1040; let mut w: Vec<i32> = Vec::new(); let v: Vec<i32> = one(a, w); return 0 - v.get(0).as_i64(); }
"#,
        ),
        (
            "`fill` called at its right instance only",
            r#"module tool;
fn fill<T>(x: T, d: (i64, i64)) -> Vec<T> { let mut v: Vec<T> = Vec::new(); let n: i64 = v.push(d); return v; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let x: (i64, i64) = (0, 0); let v = fill(x, (1, 40)); let (a, b) = v.get(0); return 0 - (a * 1000 + b); }
"#,
        ),
    ];
    let mut wrong: Vec<String> = Vec::new();
    for (label, generic, twin) in &pairs {
        let (g, t) = (answer(generic), answer(twin));
        if g.is_err() || g != t {
            wrong.push(format!(
                "{label}: the generic program answers {g:?}, its concrete twin {t:?}\n{generic}"
            ));
        }
    }
    for (label, src, codes) in &refused {
        let got = codes_of(src);
        if got != *codes {
            wrong.push(format!(
                "{label}: got {got:?}, want exactly {codes:?}\n{src}"
            ));
        }
    }
    for (label, src) in &controls {
        let got = answer(src);
        if got != Ok(1040) {
            wrong.push(format!("{label}: got {got:?}, want 1040\n{src}"));
        }
    }
    assert!(
        wrong.is_empty(),
        "{} programs answer otherwise:\n\n{}",
        wrong.len(),
        wrong.join("\n\n")
    );
}

/// LA-1's two costs (car C8's last commit; C6's last review, its S1): programs `main` ran only
/// because a type their body wrote did not resolve are refused, now that it resolves to the
/// instance's type. Each is pinned at its exact codes beside what a program should write instead,
/// which returns the value the program meant. (1) A polymorphic recursion: a generic that calls
/// itself at a bigger type (`down::<Vec<T> >`, `Bq::down::<Bq<A> >`, or a local
/// `Option<Option<T> >` passed on) asks for one instance per level, without end, and reaches the
/// depth limit (T151, or T150 for an associated function); on `main` the written `Vec<T>` was an
/// unknown name, one instance, and the recursion ran. Write the recursion at the instance it is
/// in (`down::<T>`, or pass the same value on). (2) A type parameter named like a type its body
/// writes bare now stands for the parameter in that body, shadowing the type: `fn f<T>` beside a
/// `record T` whose literal the body builds. Name the type parameter apart from the types the body
/// writes (`fn f<U>`). Written with type arguments the name means the type, as on `main` (`fn
/// f<Vec>` with a `Vec<i64>` local returns 1040; the next test): a type parameter takes none.
/// Every program is answered before the one assertion.
#[test]
fn written_types_that_resolve_refuse_two_shapes_main_ran() {
    let tool = |items: &str, body: &str| {
        format!(
            "module tool;\n{items}pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {{\n{body}\n}}\n"
        )
    };
    let bq = "record Bq<A> { val: A }\n";
    let record_t = "record T { a: i64 }\n";
    // (label, the program `main` ran, its exact codes now, what to write instead)
    let costs: [(&str, String, &[&str], String); 4] = [
        (
            "p1, `down::<Vec<T> >` recurses at a bigger type",
            tool(
                "fn down<T>(n: i64) -> i64 { if n == 0 { return 1040; } return down::<Vec<T> >(n - 1); }\n",
                "    return 0 - down::<i64>(3);",
            ),
            &["T151"],
            tool(
                "fn down<T>(n: i64) -> i64 { if n == 0 { return 1040; } return down::<T>(n - 1); }\n",
                "    return 0 - down::<i64>(3);",
            ),
        ),
        (
            "p2, an associated function recursing at `Bq<A>`",
            tool(
                &format!(
                    "{bq}impl Bq<A> {{ fn down(n: i64) -> i64 {{ if n == 0 {{ return 1040; }} return Bq::down::<Bq<A> >(n - 1); }} }}\n"
                ),
                "    return 0 - Bq::down::<i64>(3);",
            ),
            &["T150"],
            tool(
                &format!(
                    "{bq}impl Bq<A> {{ fn down(n: i64) -> i64 {{ if n == 0 {{ return 1040; }} return Bq::down::<A>(n - 1); }} }}\n"
                ),
                "    return 0 - Bq::down::<i64>(3);",
            ),
        ),
        (
            "p3, a local `Option<Option<T> >` passed on",
            tool(
                "fn down<T>(n: i64, o: Option<T>) -> i64 { if n == 0 { return 1040; } let p: Option<Option<T> > = Option::None; return down(n - 1, p); }\n",
                "    let o: Option<i64> = Option::None;\n    return 0 - down(3, o);",
            ),
            &["T151"],
            tool(
                "fn down<T>(n: i64, o: Option<T>) -> i64 { if n == 0 { return 1040; } return down(n - 1, o); }\n",
                "    let o: Option<i64> = Option::None;\n    return 0 - down(3, o);",
            ),
        ),
        (
            "p10, `fn f<T>` beside a `record T` its body writes",
            tool(
                &format!(
                    "{record_t}fn f<T>(x: T) -> i64 {{ let mut v: Vec<T> = Vec::new(); let n: i64 = v.push(T {{ a: 1040 }}); let r = v.get(0); return r.a; }}\n"
                ),
                "    let k: i32 = 1;\n    return 0 - f(k);",
            ),
            &["T071", "T122"],
            tool(
                &format!(
                    "{record_t}fn f<U>(x: U) -> i64 {{ let mut v: Vec<T> = Vec::new(); let n: i64 = v.push(T {{ a: 1040 }}); let r = v.get(0); return r.a; }}\n"
                ),
                "    let k: i32 = 1;\n    return 0 - f(k);",
            ),
        ),
    ];
    let mut wrong: Vec<String> = Vec::new();
    for (label, program, codes, instead) in &costs {
        let want: Result<i64, Vec<String>> = Err(codes.iter().map(|c| c.to_string()).collect());
        let got = answer(program);
        if got != want {
            wrong.push(format!("{label}: got {got:?}, want {want:?}\n{program}"));
        }
        let got = answer(instead);
        if got != Ok(1040) {
            wrong.push(format!(
                "{label}, written instead: got {got:?}, want Ok(1040)\n{instead}"
            ));
        }
    }
    assert!(
        wrong.is_empty(),
        "{} programs answer wrongly:\n\n{}",
        wrong.len(),
        wrong.join("\n\n")
    );
}

/// C8's first review, its S1: a type parameter the body writes WITH type arguments (`U<i64,
/// bool>`, `fn(y: U<str>) -> U<bool>`, `inner::<U<i64> >`, `Bx<i64>` under a parameter named `Bx`)
/// took the instance's binding with the arguments dropped since the cause fix, so each body was
/// accepted at any instance (m08b, m08c and m07b returned 1040). Such a parameter is left out of
/// the substitution for that written type, which resolves as it did on `main`: unknown and refused
/// (T046; T049 and T071, each twice: at the closure's and `f`'s returns, at the closure's and
/// `inner`'s arguments), or the type of that name, here a record whose literal does not fit it
/// (T071). Each is pinned at its exact codes beside the spelling that compiles, which returns 1040.
/// A name written with arguments can then mean only a type, so `fn f<Vec>` with a local `Vec<i64>`
/// (n10, the cause fix's stated cost until this fix, {T150, T041, T130, T132}) returns 1040 again,
/// as on `main` and as its twin named apart. Every program is answered before the one assertion.
#[test]
fn a_type_parameter_written_with_type_arguments_is_not_substituted() {
    let rows: [ControlRow; 8] = [
        (
            "m08b, `let y: U<i64, bool> = x;`",
            "module tool;\nfn f<U>(x: U @Mut) -> U { let y: U<i64, bool> = x; return y; }\npub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let k: i64 = 1040; return 0 - f(k); }\n",
            Err(vec!["T046".to_string()]),
        ),
        (
            "m08b's spelling that compiles, `let y: U = x;`",
            "module tool;\nfn f<U>(x: U @Mut) -> U { let y: U = x; return y; }\npub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let k: i64 = 1040; return 0 - f(k); }\n",
            Ok(1040),
        ),
        (
            "m08c, `fn(y: U<str>) -> U<bool>` and `inner::<U<i64> >`",
            "module tool;\nfn inner<V>(v: V @Mut) -> V { return v; }\nfn f<U>(x: U @Mut) -> U { let g = fn(y: U<str> @Mut) -> U<bool> { return y; }; return inner::<U<i64> >(g(x)); }\npub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let k: i64 = 1040; return 0 - f(k); }\n",
            Err(vec![
                "T049".to_string(),
                "T071".to_string(),
                "T071".to_string(),
                "T049".to_string(),
            ]),
        ),
        (
            "m08c's spelling that compiles, `fn(y: U) -> U` and `inner::<U>`",
            "module tool;\nfn inner<V>(v: V @Mut) -> V { return v; }\nfn f<U>(x: U @Mut) -> U { let g = fn(y: U @Mut) -> U { return y; }; return inner::<U>(g(x)); }\npub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let k: i64 = 1040; return 0 - f(k); }\n",
            Ok(1040),
        ),
        (
            "m07b, `Bx<i64>` under a parameter named `Bx`, the literal's `v` a `bool`",
            "module tool;\nrecord Bx<T> { v: T, w: i64 }\nfn f<Bx>(x: Bx @Mut) -> i64 { let b: Bx<i64> = Bx { v: true, w: 1040 }; return b.w; }\npub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let c: Bx<bool> = Bx { v: false, w: 7 }; return 0 - f(c); }\n",
            Err(vec!["T071".to_string()]),
        ),
        (
            "m07b's spelling that compiles, the parameter named apart and `Bx<bool>` written",
            "module tool;\nrecord Bx<T> { v: T, w: i64 }\nfn f<P>(x: P @Mut) -> i64 { let b: Bx<bool> = Bx { v: true, w: 1040 }; return b.w; }\npub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let c: Bx<bool> = Bx { v: false, w: 7 }; return 0 - f(c); }\n",
            Ok(1040),
        ),
        (
            "n10, `fn f<Vec>` with a `Vec<i64>` local",
            "module tool;\nfn f<Vec>(x: Vec) -> i64 { let v: Vec<i64> = Vec::new(); return v.len() + 1040; }\npub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {\n    let k: i32 = 5;\n    return 0 - f(k);\n}\n",
            Ok(1040),
        ),
        (
            "n10's twin, the parameter named `V`",
            "module tool;\nfn f<V>(x: V) -> i64 { let v: Vec<i64> = Vec::new(); return v.len() + 1040; }\npub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {\n    let k: i32 = 5;\n    return 0 - f(k);\n}\n",
            Ok(1040),
        ),
    ];
    let mut wrong: Vec<String> = Vec::new();
    for (label, src, want) in &rows {
        let got = answer(src);
        if got != *want {
            wrong.push(format!("{label}: got {got:?}, want {want:?}\n{src}"));
        }
    }
    assert!(
        wrong.is_empty(),
        "{} programs answer wrongly:\n\n{}",
        wrong.len(),
        wrong.join("\n\n")
    );
}

/// OPEN, found in SR-032's sixth review and not part of it, narrowed by remediation defect MA-1
/// (car C6): a generic function's or generic impl's signature is not held to the arity rule
/// (T231), so `fn keep<T>(o: Option, d: T)` compiles where its non-generic twin is T231, and
/// declares a parameter of an enum type written without type arguments. The routes that gave such
/// a parameter a payload went through a method's argument, which since car C6 is held to its
/// parameter's type (`a_methods_argument_is_held_to_its_parameter_type`); what stays open here is
/// the signature itself.
#[test]
fn known_gap_generic_signature_skips_the_arity_check() {
    let signature = "module tool;
fn keep<T>(o: Option, d: T) -> T { return d; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    return 0 - keep(None, 5);
}
";
    let non_generic = "module tool;
fn keep(o: Option, d: i64) -> i64 { return d; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    return 0 - keep(None, 5);
}
";
    assert_eq!(codes_of(non_generic), vec!["T231"]);
    assert_eq!(
        neg(signature),
        5,
        "known gap moved: update tests/attack/KNOWN_GAPS.md"
    );
}

/// OPEN, found in this change's sixth review and not part of it: an unborrowed array passes for a
/// slice parameter. `type_compatible`'s slice arm, written for `&[T; N]`, also takes `[T; N]`, and
/// no coercion builds a slice at the call, so `count(arr)` for `xs: &[i32]` reads the array's first
/// element as its length (7). The borrowed twin reads back 3.
#[test]
fn known_gap_unborrowed_array_passes_for_a_slice_parameter() {
    let template = "module tool;
fn count(xs: &[i32]) -> i64 {
    let n: u32 = xs.len();
    return n.as_i64();
}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let arr: [i32; 3] = [7, 8, 9];
    return 0 - count(ARR);
}
";
    assert_eq!(neg(&template.replace("ARR", "&arr")), 3);
    assert_eq!(
        neg(&template.replace("ARR", "arr")),
        7,
        "known gap moved: update tests/attack/KNOWN_GAPS.md"
    );
}

/// OPEN, narrowed by remediation defect ST-1's first review (C3, 2026-11-12): a type argument that
/// no payload and no slot binds is still typed `Type::Error` with no diagnostic (`let e =
/// Either::L(7);` is `Either<i64, Error>`, and `Option::None` with no slot is `Option<Error>`), and
/// a use of an arm binding typed by it that is not an operator compiles. A value can no longer be
/// written into such a part where the type checker sees the write (an assignment, an array
/// element, a generic part, a method's argument:
/// `a_value_written_into_a_part_its_place_leaves_unknown_is_refused`), so the entry's payload read
/// (4294967301) is refused, and since car C4 (remediation defect UT-1) neither can one be written
/// into a slot such a part left unknown as a whole
/// (`a_value_written_into_a_wholly_unknown_slot_is_refused`), so the `R` arm here holds nothing on
/// a path that runs: the read `let s = r;` compiles as dead code.
#[test]
fn known_gap_unreported_error_type_argument_gets_no_diagnostic() {
    let src = "module tool;
enum Either<A, B> { L(A), R(B) }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let e = Either::L(7);
    match e {
        Either::L(v) => { return 0 - v; },
        Either::R(r) => { let s = r; return 0 - 2; },
    }
    return 0;
}
";
    assert_eq!(
        neg(src),
        7,
        "known gap moved: update tests/attack/KNOWN_GAPS.md"
    );
}

/// OPEN, found while fixing remediation defect UT-1 (car C4) and the same on `main`: a read of a
/// value whose type nothing determined (`t` after `let r = Err(5); let t = r?;`) that no ordinary
/// diagnostic refuses can end in an internal code where an ordinary diagnostic is meant. A
/// condition on it (`if t`, `while t`, `t && true`, a match guard `if t`) is let through by the
/// type checker, which reads a whole `Type::Error` there as already reported, and the formal
/// verifier then refuses the module the compiler built (I013); `!t` and a literal, range or slice
/// pattern matched against it are refused by the lowering, which meets the unit `t` lowers to
/// (Y002), the cases C4's first review listed (N3). Each read is dead code (no value can reach
/// `t`), so nothing runs wrong. Each twin gives the value its full type, compiles and reads back.
#[test]
fn known_gap_condition_on_a_value_nothing_determined_ends_in_an_internal_code() {
    let inner = |r: &str, read: &str| {
        format!(
            "fn inner() -> Result<(i32, i64), i64> {{\n    let r{r} = ERR(5);\n    let t = r?;\n{read}\n    return ERR(7);\n}}\n"
        )
    };
    let body = "    return 0 - read(inner());";
    let flag = ": Result<bool, i64>";
    let int = ": Result<i64, i64>";
    let pair = ": Result<[i64; 2], i64>";
    let reads: [(&str, &str, &[&str]); 8] = [
        ("    if t { return OK((1, 2)); }", flag, &["I013"]),
        ("    while t { return OK((1, 2)); }", flag, &["I013"]),
        ("    if t && true { return OK((1, 2)); }", flag, &["I013"]),
        (
            "    let k: i64 = 3;\n    match k { 3 if t => { return OK((1, 2)); }, _ => { return ERR(8); }, }",
            flag,
            &["I013"],
        ),
        ("    if !t { return OK((1, 2)); }", flag, &["Y002"]),
        (
            "    match t { 1 => { return OK((1, 2)); }, _ => { return ERR(8); }, }",
            int,
            &["Y002"],
        ),
        (
            "    match t { 1..=5 => { return OK((1, 2)); }, _ => { return ERR(8); }, }",
            int,
            &["Y002", "Y002"],
        ),
        (
            "    match t { [a, ..rest] => { return OK((1, 2)); }, _ => { return ERR(8); }, }",
            pair,
            &["Y002"],
        ),
    ];
    for (read, full, _) in &reads {
        for (twin, ok) in wholly_unknown_program(&inner(full, read), body) {
            assert_eq!(neg(&twin), 999, "twin, spelled `{ok}`:\n{twin}");
        }
    }
    for (read, _, codes) in &reads {
        for (src, ok) in wholly_unknown_program(&inner("", read), body) {
            assert_eq!(
                codes_of(&src),
                codes.to_vec(),
                "known gap moved: update tests/attack/KNOWN_GAPS.md (spelled `{ok}`):\n{src}"
            );
        }
    }
}

/// OPEN (remediation defect UT-2), found in C4's round-3 review and the same on `main`: a generic
/// record or enum carries a type argument nothing determined out whole, under a function's
/// parameter. `type_compatible` and `unknown_part_filled` compare a named type's type arguments
/// one way, with `Error` fitting any, so `H<Error>` fits `H<(i64, i64)>` although `T` types the
/// parameter of `H`'s field `f`: C4's third round compares a function's parameters the other way
/// round where the function type is written out, not where a type argument stands in it.
/// `H { o: Option::None, f: rf }` passed whole to `callh(h: H<(i64, i64)>)`, which calls `h.f` with
/// a `(i64, i64)`, and the enum form `E::A(Option::None, rf)` passed to `calle(e: E<(i64, i64)>)`,
/// read 171798692840 for the `(i32, i64)` reader, where 1040 is meant. Each twin gives
/// `Option::None` its type and calls at the closure's own type, and reads back.
#[test]
fn known_gap_generic_record_or_enum_carries_a_function_parameter_nothing_determined() {
    let record = "module tool;
fn rdt(t: (i32, i64)) -> i64 { let (a, b) = t; return a.as_i64() * 1000 + b; }
record H<T> { o: Option<T>, f: Fn(T) -> i64 }
fn callh(h: H<(i64, i64)>) -> i64 { let k = h.f; return k((1, 40)); }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let rf = fn(t: (i32, i64)) -> i64 { return rdt(t); };
    let h = H { o: Option::None, f: rf };
    return 0 - callh(h);
}
";
    let record_twin = "module tool;
fn rdt(t: (i32, i64)) -> i64 { let (a, b) = t; return a.as_i64() * 1000 + b; }
record H<T> { o: Option<T>, f: Fn(T) -> i64 }
fn callh(h: H<(i32, i64)>) -> i64 { let k = h.f; return k((1, 40)); }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let rf = fn(t: (i32, i64)) -> i64 { return rdt(t); };
    let o: Option<(i32, i64)> = Option::None;
    let h = H { o: o, f: rf };
    return 0 - callh(h);
}
";
    let variant = "module tool;
fn rdt(t: (i32, i64)) -> i64 { let (a, b) = t; return a.as_i64() * 1000 + b; }
enum E<T> { A(Option<T>, Fn(T) -> i64) }
fn calle(e: E<(i64, i64)>) -> i64 { match e { E::A(o, g) => { return g((1, 40)); }, } return 0; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let rf = fn(t: (i32, i64)) -> i64 { return rdt(t); };
    let e = E::A(Option::None, rf);
    return 0 - calle(e);
}
";
    let variant_twin = "module tool;
fn rdt(t: (i32, i64)) -> i64 { let (a, b) = t; return a.as_i64() * 1000 + b; }
enum E<T> { A(Option<T>, Fn(T) -> i64) }
fn calle(e: E<(i32, i64)>) -> i64 { match e { E::A(o, g) => { return g((1, 40)); }, } return 0; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let rf = fn(t: (i32, i64)) -> i64 { return rdt(t); };
    let o: Option<(i32, i64)> = Option::None;
    let e = E::A(o, rf);
    return 0 - calle(e);
}
";
    for twin in [record_twin, variant_twin] {
        assert_eq!(neg(twin), 1040, "twin:\n{twin}");
    }
    for src in [record, variant] {
        assert_eq!(
            codes_of(src),
            Vec::<String>::new(),
            "known gap moved: update tests/attack/KNOWN_GAPS.md (UT-2):\n{src}"
        );
        assert_eq!(
            neg(src),
            171798692840,
            "known gap moved: update tests/attack/KNOWN_GAPS.md (UT-2):\n{src}"
        );
    }
}

/// OPEN, registered by remediation defect AF-1's second round (C5 review 1, S2), pre-existing and
/// outside the argument check: an impl function's `where` refinement is dropped on both sides of
/// its call. `R::need_positive(0)` for `fn need_positive(x: i64) where x > 0` compiles where the
/// free twin is T224, `R::need_positive(input_len)` where it is T211, and a method with a receiver
/// does the same; and the body gets no fact: an impl function that passes its own `x` to a free
/// `where x > 0` function is T211, although its own clause says `x > 0`. Each program is the
/// review's witness verbatim (rf1 to rf4, rf7, rf8).
#[test]
fn known_gap_impl_function_where_refinement_is_dropped() {
    let tool = |items: &str, body: &str| {
        format!(
            "module tool;\n{items}pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {{\n{body}\n}}\n"
        )
    };
    let free = "fn need_positive(x: i64) where x > 0 -> i64 { return x; }\n";
    let assoc = "record R { n: i64 }\nimpl R { fn need_positive(x: i64) where x > 0 -> i64 { return x; } }\n";
    let method = "record R { n: i64 }\nimpl R { fn need_positive(self: R, x: i64) where x > 0 -> i64 { return x; } }\n";
    assert_eq!(
        codes_of(&tool(free, "    return 0 - need_positive(0);")),
        vec!["T224"]
    );
    assert_eq!(
        codes_of(&tool(free, "    return 0 - need_positive(input_len);")),
        vec!["T211"]
    );
    for src in [
        tool(assoc, "    return 0 - R::need_positive(0);"),
        tool(assoc, "    return 0 - R::need_positive(input_len);"),
        tool(
            method,
            "    let r: R = R { n: 1 };\n    return 0 - r.need_positive(0);",
        ),
    ] {
        assert_eq!(
            codes_of(&src),
            Vec::<String>::new(),
            "known gap moved: update tests/attack/KNOWN_GAPS.md:\n{src}"
        );
    }
    let body_fact = tool(
        "fn free_positive(x: i64) where x > 0 -> i64 { return x; }\nrecord R { n: i64 }\nimpl R { fn need_positive(x: i64) where x > 0 -> i64 { return free_positive(x); } }\n",
        "    return 0 - R::need_positive(1040);",
    );
    assert_eq!(
        codes_of(&body_fact),
        vec!["T211"],
        "known gap moved: update tests/attack/KNOWN_GAPS.md:\n{body_fact}"
    );
}

/// OPEN (C6's last review, its S2), pre-existing on `main` and not the 2026-11-10 campaign's to
/// fix: three turbofish spellings are not honoured. A record literal's type arguments are never
/// read: `Bx::<bool> { val: 1040 }` returns 1040, where `let b: Bx<bool> = Bx { val: 1040 };` is
/// refused. Nor are a method call's: `r.id::<bool>(a)` with `a: i64` returns 1040, where a free
/// generic's `id::<bool>(a)` is refused. And a value path's is not honoured at a concrete type:
/// `Option::None::<i64>` is exactly T071, where `let o: Option<i64> = Option::None;` reads back.
/// Each program is the review's witness (t1, t2, t3). This test fails when any of the three is
/// honoured. Every program is answered before the one assertion.
#[test]
fn known_gap_a_turbofish_on_a_record_literal_a_method_call_or_a_value_path() {
    let tool = |items: &str, body: &str| {
        format!(
            "module tool;\n{items}pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {{\n{body}\n}}\n"
        )
    };
    let bx = "record Bx<T> { val: T }\n";
    let r0 = "record R0 { n: i64 }\nimpl R0 { fn id<U>(self: R0, u: U) -> U { return u; } }\n";
    let a = "    let a: i64 = 1040;\n";
    let t1 = tool(
        bx,
        "    let b = Bx::<bool> { val: 1040 };\n    return 0 - b.val;",
    );
    let t1_twin = tool(
        bx,
        "    let b: Bx<bool> = Bx { val: 1040 };\n    return 0 - b.val;",
    );
    let t2 = tool(
        r0,
        &format!("    let r: R0 = R0 {{ n: 1 }};\n{a}    return 0 - r.id::<bool>(a);"),
    );
    let t2_twin = tool(
        "fn id<U>(u: U) -> U { return u; }\n",
        &format!("{a}    return 0 - id::<bool>(a);"),
    );
    let t3 = tool(
        "",
        "    let o = Option::None::<i64>;\n    return 0 - o.unwrap_or(1040);",
    );
    let t3_twin = tool(
        "",
        "    let o: Option<i64> = Option::None;\n    return 0 - o.unwrap_or(1040);",
    );
    let mut wrong: Vec<String> = Vec::new();
    let mut expect = |label: &str, src: &str, want: Result<i64, Vec<String>>| {
        let got = answer(src);
        if got != want {
            wrong.push(format!("{label}: got {got:?}, want {want:?}\n{src}"));
        }
    };
    let refused = |codes: &[&str]| -> Result<i64, Vec<String>> {
        Err(codes.iter().map(|c| c.to_string()).collect())
    };
    // The refused twins' later codes are the `0 - <bool>` the honoured type makes of the return.
    expect(
        "t1's twin, the type written on the binding",
        &t1_twin,
        refused(&["T071", "T071", "T054"]),
    );
    expect(
        "t2's twin, a free generic's turbofish",
        &t2_twin,
        refused(&["T071", "T054"]),
    );
    expect(
        "t3's twin, the type written on the binding",
        &t3_twin,
        Ok(1040),
    );
    expect("t1, a record literal's turbofish", &t1, Ok(1040));
    expect("t2, a method call's turbofish", &t2, Ok(1040));
    expect("t3, a value path's turbofish", &t3, refused(&["T071"]));
    assert!(
        wrong.is_empty(),
        "known gap moved: update tests/attack/KNOWN_GAPS.md (the turbofish entry) and this test. \
         {} programs:\n\n{}",
        wrong.len(),
        wrong.join("\n\n")
    );
}

/// OPEN (C6's last review, its N1): a bare type-parameter annotation is refused at an instance where
/// the parameter is a non-generic record or enum. `let y: T = x;` at the `R2` (a record) or `E` (an
/// enum) instance is T046 ("non-generic record/named annotations are not supported on `let`"),
/// where its concrete twin, `let y: R2 = x;`, returns 1040: the twin passes the `let` check's
/// shortcut, which compares the annotation's spelling with the value's type, and the generic body's
/// `T` spells differently, so the resolved `R2` meets the general refusal of a non-generic named
/// annotation. Fail-closed: refused, never a wrong value. A reassigned local (`let mut y: T = z;`)
/// behaves the same. This test fails when the generic form returns its twin's value.
#[test]
fn known_gap_a_bare_type_parameter_annotation_at_a_non_generic_record_or_enum_instance() {
    let head = "module tool;\nrecord R2 { a: i32, b: i64 }\nenum E { A(i32, i64), B }\n";
    let read_record = "fn rd(v: R2) -> i64 { return v.a.as_i64() * 1000 + v.b; }\n";
    let read_enum = "fn rd(v: E) -> i64 { match v { E::A(p, q) => { return p.as_i64() * 1000 + q; }, E::B => { return 7; }, } return 7; }\n";
    let record_main = "pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let a: R2 = R2 { a: 1, b: 40 }; let z: R2 = R2 { a: 0, b: 7 }; return 0 - rd(f(a, z)); }\n";
    let enum_main = "pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let a: E = E::A(1, 40); let z: E = E::B; return 0 - rd(f(a, z)); }\n";
    let bodies = [
        "let y: {T} = x; return y;",
        "let mut y: {T} = z; y = x; return y;",
    ];
    let mut wrong: Vec<String> = Vec::new();
    for body in bodies {
        for (ty, read, main) in [
            ("R2", read_record, record_main),
            ("E", read_enum, enum_main),
        ] {
            let generic = format!(
                "{head}{read}fn f<T>(x: T @Mut, z: T @Mut) -> T {{ {} }}\n{main}",
                body.replace("{T}", "T")
            );
            let twin = format!(
                "{head}{read}fn f(x: {ty} @Mut, z: {ty} @Mut) -> {ty} {{ {} }}\n{main}",
                body.replace("{T}", ty)
            );
            let got = answer(&twin);
            if got != Ok(1040) {
                wrong.push(format!(
                    "the twin at {ty}: got {got:?}, want Ok(1040)\n{twin}"
                ));
            }
            let got = answer(&generic);
            if got != Err(vec!["T046".to_string()]) {
                wrong.push(format!("at {ty}: got {got:?}, want T046\n{generic}"));
            }
        }
    }
    assert!(
        wrong.is_empty(),
        "known gap moved: update tests/attack/KNOWN_GAPS.md (N1) and this test. {} programs:\n\n{}",
        wrong.len(),
        wrong.join("\n\n")
    );
}

/// OPEN (C6's last review, its N2): call order decides when a typed argument and an integer
/// literal reach one generic's instance. An integer literal's instance shares `i64`'s key (a
/// literal's type mangles as `i64`), but a type the body writes takes only the instance's fully
/// determined bindings, and a literal's is not one: `id(a); id(1040)` with `a: i64` checks the
/// body at `i64` first and returns 2080, where `id(1040); id(a)` checks it at the literal first,
/// leaves `let y: T = x;` unresolved and is T046. Neither reads a wrong value. This test fails when
/// the order stops deciding.
#[test]
fn known_gap_call_order_decides_when_a_literal_and_a_typed_argument_share_an_instance() {
    let id = "fn id<T>(x: T) -> T { let y: T = x; return y; }\n";
    let typed_first = format!(
        "module tool;\n{id}pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {{ let a: i64 = 1040; let s: i64 = id(a); return 0 - (s + id(1040)); }}\n"
    );
    let literal_first = format!(
        "module tool;\n{id}pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {{ let a: i64 = 1040; let s: i64 = id(1040); return 0 - (s + id(a)); }}\n"
    );
    assert_eq!(
        answer(&typed_first),
        Ok(2080),
        "known gap moved: update tests/attack/KNOWN_GAPS.md (N2):\n{typed_first}"
    );
    assert_eq!(
        answer(&literal_first),
        Err(vec!["T046".to_string()]),
        "known gap moved: update tests/attack/KNOWN_GAPS.md (N2):\n{literal_first}"
    );
}

/// KNOWN GAP, OPEN (VT-1; C8's last review, its S1; pre-existing on `main`, neither opened nor
/// widened by car C8): a variant call's turbofish is never read. The type checker types a variant
/// constructor's payload by itself and infers the enum's type arguments from it (`calls.rs`, its
/// Fallback 2), whatever the turbofish names, so `E::V::<bool>(1040)` (vt1), the bare
/// `V::<bool>(1040)` (vt1b) and, in a generic body, `E::V::<U<bool, str> >(x)` (vt2) are accepted
/// and return 1040, the payload read at its own type. Their twins are refused: the type written on
/// the binding (vt1c, {T041, T054}) and a free generic function's turbofish (vt1d, {T054, T071}).
/// Written to FAIL on the day the turbofish is read. Every program is answered before the one
/// assertion; codes are compared as sets.
#[test]
fn known_gap_a_variant_calls_turbofish_is_never_read() {
    let rows: [ControlRow; 5] = [
        (
            "vt1, `E::V::<bool>(1040)`, a payload of i64",
            r#"module tool;
enum E<T> { V(T), N }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let e = E::V::<bool>(1040);
    match e { E::V(v) => { return 0 - v; }, E::N => { return 0; }, }
    return 0;
}
"#,
            Ok(1040),
        ),
        (
            "vt1b, the bare `V::<bool>(1040)`",
            r#"module tool;
enum E<T> { V(T), N }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let e = V::<bool>(1040);
    match e { E::V(v) => { return 0 - v; }, E::N => { return 0; }, }
    return 0;
}
"#,
            Ok(1040),
        ),
        (
            "vt2, `E::V::<U<bool, str> >(x)` in a generic body",
            r#"module tool;
enum E<T> { V(T), N }
fn f<U>(x: U) -> U {
    let e = E::V::<U<bool, str> >(x);
    match e { E::V(v) => { return v; }, E::N => { return x; }, }
    return x;
}
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let k: i64 = 1040; let t: bool = f(true); return 0 - f(k); }
"#,
            Ok(1040),
        ),
        (
            "vt1c, the control: `let e: E<bool> = E::V(1040);`",
            r#"module tool;
enum E<T> { V(T), N }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let e: E<bool> = E::V(1040);
    match e { E::V(v) => { return 0 - v; }, E::N => { return 0; }, }
    return 0;
}
"#,
            Err(vec!["T041".to_string(), "T054".to_string()]),
        ),
        (
            "vt1d, the control: a free generic's `id::<bool>(a)`, `a: i64`",
            r#"module tool;
fn id<U>(u: U) -> U { return u; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
    let a: i64 = 1040;
    return 0 - id::<bool>(a);
}
"#,
            Err(vec!["T054".to_string(), "T071".to_string()]),
        ),
    ];
    let mut wrong: Vec<String> = Vec::new();
    for (label, src, measured) in &rows {
        let got = answer(src).map_err(|mut codes| {
            codes.sort();
            codes
        });
        if got != *measured {
            wrong.push(format!("{label}: got {got:?}, want {measured:?}\n{src}"));
        }
    }
    assert!(
        wrong.is_empty(),
        "known gap moved: update tests/attack/KNOWN_GAPS.md (\"A variant call's turbofish is never read\") and this test. {} \
         programs:\n\n{}",
        wrong.len(),
        wrong.join("\n\n")
    );
}

/// KNOWN GAP, OPEN (C8's last review, its S2; pre-existing on `main`, neither opened nor widened by
/// car C8): a body that writes `F<B>` under a higher-kinded `F` is refused. The substitution a
/// written type takes keeps only an instance's concrete bindings (`written_type_subst`), and a
/// binding to a type constructor is not concrete (`type_is_concrete`), so `F` is not bound there
/// and `F<B>` resolves as on `main`, to a type no one declared: h01's `let r: F<B> =
/// xs.fmap(f);` is T046 where h00, the same function with no written `F<..>`, returns 1040. The
/// arm `resolve_written_type` keeps for a `TypeCtor` binding does not apply today. Written to FAIL
/// on the day such a body is accepted. Every program is answered before the one assertion; codes
/// are compared as sets.
#[test]
fn known_gap_a_body_that_writes_f_of_b_under_a_higher_kinded_f_is_refused() {
    let rows: [ControlRow; 2] = [
        (
            "h00, the control: the body writes no `F<..>`",
            r#"module tool;
record Box<T> { val: T }
record Cell<T> { c: T }
trait Functor { fn fmap<A, B>(self: Self<A>, f: Fn(A) -> B) -> Self<B>; }
impl Functor for Box { fn fmap<A, B>(self: Box<A>, f: Fn(A) -> B) -> Box<B> { return Box { val: f(self.val) }; } }
impl Functor for Cell { fn fmap<A, B>(self: Cell<A>, f: Fn(A) -> B) -> Cell<B> { return Cell { c: f(self.c) }; } }
fn idv<V>(v: V) -> V { return v; }
fn map<F: * -> * + Functor, A, B>(xs: F<A>, f: Fn(A) -> B) -> F<B> { return xs.fmap(f); }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let k: i64 = 1000; let b: Box<i64> = Box { val: k }; let c: Box<i64> = map(b, fn(x: i64) -> i64 { return x + 40; }); return 0 - c.val; }
"#,
            Ok(1040),
        ),
        (
            "h01, `let r: F<B> = xs.fmap(f); return r;` (1040 meant)",
            r#"module tool;
record Box<T> { val: T }
record Cell<T> { c: T }
trait Functor { fn fmap<A, B>(self: Self<A>, f: Fn(A) -> B) -> Self<B>; }
impl Functor for Box { fn fmap<A, B>(self: Box<A>, f: Fn(A) -> B) -> Box<B> { return Box { val: f(self.val) }; } }
impl Functor for Cell { fn fmap<A, B>(self: Cell<A>, f: Fn(A) -> B) -> Cell<B> { return Cell { c: f(self.c) }; } }
fn idv<V>(v: V) -> V { return v; }
fn map<F: * -> * + Functor, A, B>(xs: F<A>, f: Fn(A) -> B) -> F<B> { let r: F<B> = xs.fmap(f); return r; }
pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let k: i64 = 1000; let b: Box<i64> = Box { val: k }; let c: Box<i64> = map(b, fn(x: i64) -> i64 { return x + 40; }); return 0 - c.val; }
"#,
            Err(vec!["T046".to_string()]),
        ),
    ];
    let mut wrong: Vec<String> = Vec::new();
    for (label, src, measured) in &rows {
        let got = answer(src).map_err(|mut codes| {
            codes.sort();
            codes
        });
        if got != *measured {
            wrong.push(format!("{label}: got {got:?}, want {measured:?}\n{src}"));
        }
    }
    assert!(
        wrong.is_empty(),
        "known gap moved: update tests/attack/KNOWN_GAPS.md (\"A body that writes `F<B>` under a higher-kinded `F` is refused\") and this test. {} \
         programs:\n\n{}",
        wrong.len(),
        wrong.join("\n\n")
    );
}
