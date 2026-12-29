//! LG — lexical generics (`docs/specs/lexical-generics.md`): a generic call resolves like a
//! non-generic one (LG-1), its body is checked in its DEFINER's scope (LG-2, LG-3), the
//! definer alone governs its security walks (LG-4), the instance is named after and filed
//! with its definer (LG-5), and single-ring filing is unchanged (LG-6).
//!
//! Each pin is an EXACT code set beside the non-generic twin that must produce the same set
//! (SC-P4), or an inspection of the typed program for what naming and filing did. The ring
//! and trust consequences of LG-4 are pinned in `effect_ring_routing.rs` and
//! `effect_ring_scope.rs`, the two-ring emission in `wasm_two_ring_indices.rs` and
//! `two_ring_call_indices.rs`; this file holds the resolution, scope, naming and filing pins.
//!
//! No literal here may be a program production ACCEPTS that the self-hosted compiler would
//! compile differently: every accepted literal under `crates/*/tests` joins SHP-0's X corpus
//! (`selfhost_backend_parity.rs`), where a divergence is the forbidden verdict. The one such
//! shape — two modules each defining a PRIVATE generic of one name — is therefore pinned only
//! in its `pub` form, which production refuses (spec §8).

use std::collections::BTreeSet;

use sigil_compiler::ast::Ring;
use sigil_compiler::diagnostics::Severity;
use sigil_compiler::typed_ast::TypedProgram;
use sigil_compiler::{
    CompileOptions, Diagnostic, compile_module, compile_project, name_resolution, parser,
    source::SourceFile, type_check,
};

/// Compile one source file (named after its first module, per M001) through the whole
/// pipeline and return the exact set of diagnostic codes; empty on acceptance.
fn codes(file: &str, src: &str) -> BTreeSet<String> {
    code_set(&diagnostics(file, src))
}

/// Every diagnostic the whole pipeline reports for one source file; empty on acceptance.
fn diagnostics(file: &str, src: &str) -> Vec<Diagnostic> {
    match compile_project(
        vec![SourceFile::new(file, src)],
        None,
        CompileOptions::default(),
    ) {
        Ok(_) => Vec::new(),
        Err(e) => e.diagnostics().to_vec(),
    }
}

fn code_set(diags: &[Diagnostic]) -> BTreeSet<String> {
    diags
        .iter()
        .map(|d| d.code().as_str().to_string())
        .collect()
}

fn set(codes: &[&str]) -> BTreeSet<String> {
    codes.iter().map(|c| c.to_string()).collect()
}

/// Parse → resolve → type-check, stopping before the security passes and before AIR: the
/// call-site gates (T253 / T254 / T255) are type-check verdicts, and a region-polymorphic
/// program is type-valid before its codegen is (`region_poly.rs`).
fn typecheck(file: &str, src: &str) -> Result<TypedProgram, BTreeSet<String>> {
    let source = SourceFile::new(file, src);
    let (ast, parse_diags) = parser::parse(&source);
    assert!(
        !parse_diags.iter().any(|d| d.severity() == Severity::Error),
        "{file}: source must parse cleanly: {parse_diags:?}"
    );
    let resolved = name_resolution::resolve(&ast).map_err(|diags| code_set(&diags))?;
    type_check::check_with_options(&resolved, &CompileOptions::default())
        .map(|(typed, _registry)| typed)
        .map_err(|diags| code_set(&diags))
}

fn typecheck_codes(file: &str, src: &str) -> BTreeSet<String> {
    typecheck(file, src).err().unwrap_or_default()
}

/// The typed program of a source that must type-check.
fn typed(file: &str, src: &str) -> TypedProgram {
    typecheck(file, src)
        .unwrap_or_else(|codes| panic!("{file}: expected a clean type check, got {codes:?}"))
}

/// The name of the module that FILES the function called `name` — where it sits in the typed
/// program, which decides its emission order and ring (LG-5).
fn filing_module<'p>(program: &'p TypedProgram, name: &str) -> &'p str {
    program
        .modules
        .iter()
        .find(|m| m.functions.iter().any(|f| f.name == name))
        .map(|m| m.name.as_str())
        .unwrap_or_else(|| {
            let all: Vec<&str> = program
                .modules
                .iter()
                .flat_map(|m| m.functions.iter().map(|f| f.name.as_str()))
                .collect();
            panic!("no function `{name}` in the typed program; functions: {all:?}")
        })
}

/// Every function name in the typed program containing `needle`, in filing order.
fn functions_containing(program: &TypedProgram, needle: &str) -> Vec<String> {
    program
        .modules
        .iter()
        .flat_map(|m| m.functions.iter().map(|f| f.name.clone()))
        .filter(|n| n.contains(needle))
        .collect()
}

// ── LG-1: a generic free fn resolves like a non-generic one ────────────────────

const LIB_PUB_GENERIC: &str = "module lib;\npub fn ident<T>(x: T) -> T { return x; }\n";
const LIB_PUB_TWIN: &str = "module lib;\npub fn ident(x: i64) -> i64 { return x; }\n";
const LIB_PRIVATE_GENERIC: &str = "module lib;\nfn ident<T>(x: T) -> T { return x; }\n";
const APP_BARE_CALL: &str =
    "module app;\npub fn run() -> i64 { let v: i64 = ident(42); return v; }\n";

/// LG-1: a bare call to another module's generic needs `use`, as any other call does. Without
/// it the call is exactly T062 in both module orders — and, since the program compiled before
/// generics obeyed `use`, the message says where the generic is and recommends an import only
/// when one would succeed (a private definer gets the `pub` remedy). With `use` it compiles.
#[test]
fn lg1_bare_generic_call_needs_use_like_its_twin() {
    let app_with_use = APP_BARE_CALL.replace("module app;\n", "module app;\nuse sigil::lib;\n");
    assert_ne!(
        app_with_use, APP_BARE_CALL,
        "the rewrite must add the import"
    );
    for (label, lib) in [
        ("generic", LIB_PUB_GENERIC),
        ("non-generic twin", LIB_PUB_TWIN),
    ] {
        assert_eq!(
            codes("lib.sigil", &format!("{lib}{APP_BARE_CALL}")),
            set(&["T062"]),
            "{label}: bare, definer first"
        );
        assert_eq!(
            codes("app.sigil", &format!("{APP_BARE_CALL}{lib}")),
            set(&["T062"]),
            "{label}: bare, caller first"
        );
        assert_eq!(
            codes("lib.sigil", &format!("{lib}{app_with_use}")),
            BTreeSet::new(),
            "{label}: imported, definer first"
        );
        assert_eq!(
            codes("app.sigil", &format!("{app_with_use}{lib}")),
            BTreeSet::new(),
            "{label}: imported, caller first"
        );
    }
    let diags = diagnostics("lib.sigil", &format!("{LIB_PUB_GENERIC}{APP_BARE_CALL}"));
    let t062 = diags
        .iter()
        .find(|d| d.code().as_str() == "T062")
        .expect("the bare generic call is T062");
    assert_eq!(
        t062.message(),
        "undefined function `ident`: a generic `ident` is defined in module `lib` but is not in \
         scope here; import its module with `use sigil::<module>;` or qualify the call as \
         `<module>::ident(...)`"
    );
    let twin_diags = diagnostics("lib.sigil", &format!("{LIB_PUB_TWIN}{APP_BARE_CALL}"));
    assert_eq!(
        twin_diags
            .iter()
            .find(|d| d.code().as_str() == "T062")
            .expect("the bare twin call is T062")
            .message(),
        "undefined function `ident`",
        "no generic of that name exists, so the twin keeps the plain wording"
    );
    let private_program = format!("{LIB_PRIVATE_GENERIC}{APP_BARE_CALL}");
    assert_eq!(codes("lib.sigil", &private_program), set(&["T062"]));
    assert_eq!(
        diagnostics("lib.sigil", &private_program)
            .iter()
            .find(|d| d.code().as_str() == "T062")
            .expect("the bare call to a private generic is T062")
            .message(),
        "undefined function `ident`: a generic `ident` is defined in module `lib` but is private; \
         mark it `pub` there, then import its module with `use sigil::<module>;` or qualify the \
         call as `<module>::ident(...)`",
        "a private definer gets the `pub` remedy, not an import that would be T155"
    );
}

/// LG-1: a qualified call to another module's PRIVATE generic is T155 in every spelling, as
/// its twin is; the self-qualified spelling `lib::ident` from inside `lib` resolves (it was
/// T062 before: the qualified spelling never reached the generic table).
#[test]
fn lg1_private_generic_qualified_is_t155_like_its_twin() {
    let lib = "module lib;\nfn ident<T>(x: T) -> T { return x; }\n";
    let twin = "module lib;\nfn ident(x: i64) -> i64 { return x; }\n";
    for (label, lib) in [("generic", lib), ("non-generic twin", twin)] {
        for path in ["lib::ident", "sigil::lib::ident"] {
            let app = format!(
                "module app;\npub fn run() -> i64 {{ let v: i64 = {path}(42); return v; }}\n"
            );
            assert_eq!(
                codes("lib.sigil", &format!("{lib}{app}")),
                set(&["T155"]),
                "{label}: `{path}` from another module"
            );
        }
        let own = format!("{lib}pub fn own() -> i64 {{ let v: i64 = lib::ident(1); return v; }}\n");
        assert_eq!(
            codes("lib.sigil", &own),
            BTreeSet::new(),
            "{label}: the self-qualified spelling resolves inside the defining module"
        );
    }
}

/// LG-1: an imported generic in the other ring is R004 at the call site, as its twin is; the
/// body is never built, so nothing it names is reported.
#[test]
fn lg1_cross_ring_generic_call_is_r004_like_its_twin() {
    let defs = "#[ring(outer)]\nmodule defs;\npub fn og<T>(x: T) -> i64 { return 7; }\n";
    let twin = "#[ring(outer)]\nmodule defs;\npub fn og(x: i64) -> i64 { return 7; }\n";
    let app = "module app;\nuse sigil::defs;\npub fn run() -> i64 { return og(1); }\n";
    for (label, defs) in [("generic", defs), ("non-generic twin", twin)] {
        assert_eq!(
            codes("defs.sigil", &format!("{defs}{app}")),
            set(&["R004"]),
            "{label}: definer first"
        );
        assert_eq!(
            codes("app.sigil", &format!("{app}{defs}")),
            set(&["R004"]),
            "{label}: caller first"
        );
    }
}

/// LG-1: a bare name matching `pub` items in two `use`'d modules is N008 whatever the kinds
/// — a non-generic in one and a generic in the other included. Before LG-1 the non-generic
/// won silently, because the generic was not in the signature index at all.
#[test]
fn lg1_ambiguous_import_is_n008_across_kinds() {
    let app = "module app;\nuse sigil::ma;\nuse sigil::mb;\n\
         pub fn run() -> i64 { let v: i64 = foo(1); return v; }\n";
    let mono = |m: &str| format!("module {m};\npub fn foo(x: i64) -> i64 {{ return 1; }}\n");
    let generic = |m: &str| format!("module {m};\npub fn foo<T>(x: T) -> i64 {{ return 2; }}\n");
    for (label, ma, mb) in [
        ("non-generic and generic", mono("ma"), generic("mb")),
        ("generic and non-generic", generic("ma"), mono("mb")),
        ("two generics", generic("ma"), generic("mb")),
        ("two non-generics (twin)", mono("ma"), mono("mb")),
    ] {
        assert_eq!(
            codes("ma.sigil", &format!("{ma}{mb}{app}")),
            set(&["N008"]),
            "{label}"
        );
    }
}

/// LG-1: the current module's own item wins over an import, whichever kind each is. The
/// imported `foo` returns `str`, so had it won the `i64` binding would have been a type error.
#[test]
fn lg1_local_item_wins_over_an_import_of_either_kind() {
    let other_mono = "module other;\npub fn foo(x: i64) -> str { return \"s\"; }\n";
    let other_generic = "module other;\npub fn foo<T>(x: T) -> str { return \"s\"; }\n";
    let app_generic = "module app;\nuse sigil::other;\n\
         fn foo<T>(x: T) -> i64 { return 1; }\n\
         pub fn run() -> i64 { let v: i64 = foo(1); return v; }\n";
    let app_mono = "module app;\nuse sigil::other;\n\
         fn foo(x: i64) -> i64 { return 1; }\n\
         pub fn run() -> i64 { let v: i64 = foo(1); return v; }\n";
    for (label, other, app) in [
        (
            "local generic over imported non-generic",
            other_mono,
            app_generic,
        ),
        (
            "local non-generic over imported generic",
            other_generic,
            app_mono,
        ),
        (
            "local generic over imported generic",
            other_generic,
            app_generic,
        ),
        (
            "local non-generic over imported non-generic (twin)",
            other_mono,
            app_mono,
        ),
    ] {
        assert_eq!(
            codes("app.sigil", &format!("{app}{other}")),
            BTreeSet::new(),
            "{label}"
        );
    }
}

/// LG-1: the turbofish on a qualified generic call reaches the checker. Before LG-1 the
/// parser dropped it on the way through `MethodCallExpr`, and the qualified spelling was T062
/// anyway. A contradicted turbofish is T071 in both spellings, as the bare twin is.
#[test]
fn lg1_qualified_turbofish_is_honoured() {
    let lib = "module lib;\npub fn pick<T>(a: T, b: T) -> i64 { return 7; }\n";
    for path in ["lib::pick", "sigil::lib::pick"] {
        let ok = format!(
            "module app;\nuse sigil::lib;\npub fn run() -> i64 {{ return {path}::<i64>(1, 2); }}\n"
        );
        assert_eq!(
            codes("lib.sigil", &format!("{lib}{ok}")),
            BTreeSet::new(),
            "`{path}::<i64>(1, 2)` resolves with its turbofish"
        );
        let mismatch = format!(
            "module app;\nuse sigil::lib;\npub fn run() -> i64 {{ return {path}::<str>(1, 2); }}\n"
        );
        assert_eq!(
            codes("lib.sigil", &format!("{lib}{mismatch}")),
            set(&["T071"]),
            "`{path}::<str>(1, 2)`: the turbofish binds T, the arguments contradict it"
        );
    }
    assert_eq!(
        codes(
            "lib.sigil",
            &format!("{lib}pub fn own() -> i64 {{ return pick::<str>(1, 2); }}\n")
        ),
        set(&["T071"]),
        "SC-P4: the bare spelling with the same turbofish is the same mismatch"
    );
}

/// LG-1: a qualified variant constructor with a turbofish and its bare spelling get the same
/// verdict (both accept here, where the turbofish agrees with the payload and the annotation).
/// This shows nothing of the turbofish itself, which is not read: the entry "A variant call's
/// turbofish is never read" in `tests/attack/KNOWN_GAPS.md`.
#[test]
fn lg1_variant_turbofish_qualified_matches_bare() {
    let qualified = "module app;\nenum E<T> { V(T), N }\n\
         pub fn run() -> i64 { let e: E<i64> = E::V::<i64>(1); return 1; }\n";
    let bare = "module app;\nenum E<T> { V(T), N }\n\
         pub fn run() -> i64 { let e: E<i64> = V::<i64>(1); return 1; }\n";
    assert_eq!(codes("app.sigil", qualified), BTreeSet::new());
    assert_eq!(codes("app.sigil", bare), BTreeSet::new());
}

/// LG-1: the call-site contracts hold a generic callee as they hold a non-generic one. Before
/// LG-1 every generic callee skipped them (it had no signature in the index): a `Region`
/// handle threaded into a generic's `Region` parameter was refused as a Global sink, while a
/// frozen value into a generic's `@Mut` parameter and the same object into a generic's frozen
/// and mutable parameters passed unchecked.
#[test]
fn lg1_call_site_gates_hold_a_generic_callee() {
    // The exclusivity gate (T255): the same object as a frozen and a mutable argument.
    let sink_generic = "module app;\nrecord Box { v: i64 }\n\
         fn sink<T>(a: Box @ReadOnly, b: Box @Mut, t: T) -> i64 { return 0; }\n\
         fn f() -> i64 ! { Alloc } { let p: Box = Box { v: 1 }; return sink(p, p, 1); }\n";
    let sink_twin = "module app;\nrecord Box { v: i64 }\n\
         fn sink(a: Box @ReadOnly, b: Box @Mut, t: i64) -> i64 { return 0; }\n\
         fn f() -> i64 ! { Alloc } { let p: Box = Box { v: 1 }; return sink(p, p, 1); }\n";
    assert_eq!(typecheck_codes("app.sigil", sink_generic), set(&["T255"]));
    assert_eq!(
        typecheck_codes("app.sigil", sink_twin),
        set(&["T255"]),
        "SC-P4 twin"
    );
    // The mutability gate (T253): a frozen (`@ReadOnly`) parameter into a `@Mut` parameter.
    let mutate_generic = "module app;\nrecord Box { v: i64 }\n\
         fn mutate<T>(b: Box @Mut, t: T) -> i64 { return 0; }\n\
         fn f(p: Box @ReadOnly) -> i64 { return mutate(p, 1); }\n";
    let mutate_twin = "module app;\nrecord Box { v: i64 }\n\
         fn mutate(b: Box @Mut, t: i64) -> i64 { return 0; }\n\
         fn f(p: Box @ReadOnly) -> i64 { return mutate(p, 1); }\n";
    assert_eq!(typecheck_codes("app.sigil", mutate_generic), set(&["T253"]));
    assert_eq!(
        typecheck_codes("app.sigil", mutate_twin),
        set(&["T253"]),
        "SC-P4 twin"
    );
    // The region sink: a `Region` handle threaded into a `Region` parameter is an allowed
    // position (accepted), and a region value into an un-annotated parameter is not (T254).
    let store_generic = "module tool;\nrecord Box { v: i64 }\n\
         fn store<T>(r: Region, b: Box @in r, t: T) -> i64 { return 0; }\n\
         fn f() -> i64 ! { Alloc } { \
             region buf(64) { let b: Box = Box { v: 1 }; let _x: i64 = store(buf, b, 1); }; \
             return 0; }\n";
    let store_twin = store_generic.replace(
        "fn store<T>(r: Region, b: Box @in r, t: T)",
        "fn store(r: Region, b: Box @in r, t: i64)",
    );
    assert_ne!(
        store_twin, store_generic,
        "the rewrite must reach the generic"
    );
    assert_eq!(
        typecheck_codes("tool.sigil", store_generic),
        BTreeSet::new()
    );
    assert_eq!(
        typecheck_codes("tool.sigil", &store_twin),
        BTreeSet::new(),
        "SC-P4 twin"
    );
    let leak_generic = "module tool;\nrecord Box { v: i64 }\n\
         fn leak<T>(b: Box, t: T) -> i64 { return 0; }\n\
         fn f() -> i64 ! { Alloc } { \
             region buf(64) { let b: Box = Box { v: 1 }; let _x: i64 = leak(b, 1); }; \
             return 0; }\n";
    let leak_twin = leak_generic.replace("fn leak<T>(b: Box, t: T)", "fn leak(b: Box, t: i64)");
    assert_ne!(
        leak_twin, leak_generic,
        "the rewrite must reach the generic"
    );
    assert_eq!(typecheck_codes("tool.sigil", leak_generic), set(&["T254"]));
    assert_eq!(
        typecheck_codes("tool.sigil", &leak_twin),
        set(&["T254"]),
        "SC-P4 twin"
    );
}

// ── LG-2: a generic body resolves in its DEFINER's scope ──────────────────────

/// LG-2: a generic body cannot name its instantiator's private functions — bare, T062; by
/// qualified path, T155 — in either module order, as the non-generic twin cannot. Before LG-2
/// the body was checked in the instantiator's scope, private functions included (KNOWN_GAPS
/// "Generic functions resolve by bare name across modules", second vector).
#[test]
fn lg2_generic_body_cannot_reach_its_instantiators_private_fns() {
    let lib = "module lib;\npub fn twice<T>(x: T, y: i64) -> i64 { return secret_helper(y); }\n";
    let host = "module host;\nuse sigil::lib;\n\
         fn secret_helper(y: i64) -> i64 { return y * 2; }\n\
         pub fn run(y: i64) -> i64 { return twice(1, y); }\n";
    assert_eq!(
        codes("lib.sigil", &format!("{lib}{host}")),
        set(&["T062"]),
        "definer first"
    );
    assert_eq!(
        codes("host.sigil", &format!("{host}{lib}")),
        set(&["T062"]),
        "caller first"
    );
    let qualified = lib.replace("return secret_helper(y);", "return host::secret_helper(y);");
    assert_ne!(qualified, lib, "the rewrite must reach the call");
    assert_eq!(
        codes("lib.sigil", &format!("{qualified}{host}")),
        set(&["T155"]),
        "qualified"
    );
    assert_eq!(
        codes("host.sigil", &format!("{host}{qualified}")),
        set(&["T155"]),
        "qualified, caller first"
    );
    // SC-P4: the non-generic twin. `host` drops its call and its import (a `use` in both
    // directions is a cyclic module dependency, N009) and `lib` imports `host`, so only the
    // body's resolution remains.
    let host_without_call = host
        .replace("use sigil::lib;\n", "")
        .replace("pub fn run(y: i64) -> i64 { return twice(1, y); }\n", "");
    assert_ne!(host_without_call, host, "the rewrite must reach the call");
    let twin = lib
        .replace("twice<T>(x: T, y: i64)", "twice(x: i64, y: i64)")
        .replace("module lib;\n", "module lib;\nuse sigil::host;\n");
    assert_ne!(twin, lib, "the rewrite must reach the generic");
    assert_eq!(
        codes("lib.sigil", &format!("{twin}{host_without_call}")),
        set(&["T062"]),
        "twin, bare"
    );
    let qualified_twin = twin.replace("return secret_helper(y);", "return host::secret_helper(y);");
    assert_eq!(
        codes("lib.sigil", &format!("{qualified_twin}{host_without_call}")),
        set(&["T155"]),
        "twin, qualified"
    );
}

/// LG-2: a generic body sees its DEFINER's imports and not its caller's: `lib`'s generic
/// reaches `util::helper` through `lib`'s own `use`, and not through the caller's.
#[test]
fn lg2_generic_body_resolves_its_definers_imports_not_the_callers() {
    let util = "module util;\npub fn helper(y: i64) -> i64 { return y + 1; }\n";
    let lib_importing = "module lib;\nuse sigil::util;\n\
         pub fn g<T>(x: T, y: i64) -> i64 { return helper(y); }\n";
    let app = "module app;\nuse sigil::lib;\npub fn run() -> i64 { return g(1, 2); }\n";
    assert_eq!(
        codes("util.sigil", &format!("{util}{lib_importing}{app}")),
        BTreeSet::new()
    );
    assert_eq!(
        codes("app.sigil", &format!("{app}{lib_importing}{util}")),
        BTreeSet::new()
    );
    let lib_bare = lib_importing.replace("use sigil::util;\n", "");
    assert_ne!(
        lib_bare, lib_importing,
        "the rewrite must remove the import"
    );
    let app_importing_util =
        app.replace("use sigil::lib;\n", "use sigil::lib;\nuse sigil::util;\n");
    assert_ne!(app_importing_util, app, "the rewrite must add the import");
    assert_eq!(
        codes(
            "util.sigil",
            &format!("{util}{lib_bare}{app_importing_util}")
        ),
        set(&["T062"]),
        "the caller's import of `util` does not reach the generic body"
    );
    assert_eq!(
        codes(
            "app.sigil",
            &format!("{app_importing_util}{lib_bare}{util}")
        ),
        set(&["T062"]),
        "the same with the caller first"
    );
}

/// LG-2, nested: a generic body that instantiates another module's generic resolves it
/// through its OWN `use`, and that generic's body resolves in ITS definer's scope — a chain
/// of two definers, each checked at home.
#[test]
fn lg2_nested_instantiation_resolves_in_each_definers_scope() {
    let lib2 = "module lib2;\nfn secret(y: i64) -> i64 { return y * 3; }\n\
         pub fn h<T>(x: T, y: i64) -> i64 { return secret(y); }\n";
    let lib =
        "module lib;\nuse sigil::lib2;\npub fn g<T>(x: T, y: i64) -> i64 { return h(x, y); }\n";
    let app = "module app;\nuse sigil::lib;\npub fn run() -> i64 { return g(1, 2); }\n";
    let src = format!("{app}{lib}{lib2}");
    assert_eq!(codes("app.sigil", &src), BTreeSet::new());
    let program = typed("app.sigil", &src);
    assert_eq!(
        functions_containing(&program, "__i64"),
        vec!["lib2::h__i64".to_string(), "lib::g__i64".to_string()],
        "each instance is named after its own definer, inner first (post-order)"
    );
    let lib_without_import = lib.replace("use sigil::lib2;\n", "");
    assert_ne!(
        lib_without_import, lib,
        "the rewrite must remove the import"
    );
    assert_eq!(
        codes("app.sigil", &format!("{app}{lib_without_import}{lib2}")),
        set(&["T062"]),
        "without `lib`'s own import, `h` does not resolve in `g`'s body"
    );
}

// ── LG-3: an impl-method body resolves in its DEFINER's `use` scope ────────────

/// LG-3: a generic impl-method body resolves a single-segment callee against the DEFINER's
/// `use` scope, never the instantiating module's. `defs` has no `helper` and no import, so the
/// call is T062 even when the instantiator imports a module that exports one; give `defs` the
/// import and it compiles.
#[test]
fn lg3_impl_method_body_resolves_only_in_its_definers_scope() {
    let evil = "module evil;\npub fn helper() -> i64 { return 777; }\n";
    let defs = "module defs;\nrecord Box<T> { v: T }\n\
         impl Box<T> {\n\
             pub fn go(self: Box<T>) -> i64 { return helper(); }\n\
         }\n";
    let user = "module user;\nuse sigil::defs;\nuse sigil::evil;\n\
         pub fn boot() -> i64 { let b: Box<i64> = Box { v: 1 }; return b.go(); }\n";
    assert_eq!(
        codes("defs.sigil", &format!("{defs}{user}{evil}")),
        set(&["T062"]),
        "definer first"
    );
    assert_eq!(
        codes("user.sigil", &format!("{user}{defs}{evil}")),
        set(&["T062"]),
        "caller first"
    );
    let importing_defs = defs.replace("module defs;\n", "module defs;\nuse sigil::evil;\n");
    assert_ne!(importing_defs, defs, "the rewrite must add the import");
    assert_eq!(
        codes("defs.sigil", &format!("{importing_defs}{user}{evil}")),
        BTreeSet::new(),
        "the definer's own import is what the body sees"
    );
}

// ── LG-5: naming, dedup and filing ────────────────────────────────────────────

/// LG-5: two modules instantiating one generic at one type share ONE instance, named after the
/// definer. Before LG-5 each caller got `{caller}::id__i64`, and the two shared the export
/// name `id__i64` — an I013 at certification; the program compiles now.
#[test]
fn lg5_two_callers_share_one_definer_named_instance() {
    let src = "module a;\nuse sigil::lib;\npub fn ta() -> i64 { let r: i64 = id(1); return r; }\n\
         module lib;\npub fn id<T>(x: T) -> T { return x; }\n\
         module b;\nuse sigil::lib;\npub fn tb() -> i64 { let r: i64 = id(2); return r; }\n";
    let program = typed("a.sigil", src);
    assert_eq!(
        functions_containing(&program, "id__i64"),
        vec!["lib::id__i64".to_string()],
        "one instance, named after its definer"
    );
    compile_module(src).unwrap_or_else(|err| {
        panic!(
            "two callers at one type must compile: {:?}",
            err.diagnostics()
                .iter()
                .map(|d| d.code().as_str().to_string())
                .collect::<Vec<_>>()
        )
    });
}

/// LG-5: an instance is FILED into the first module whose ring is its definer's — in a
/// two-ring program the first module of that ring, not the first module of the program and
/// not necessarily the definer. The filing module's ring is what `air::lower` emits it in.
#[test]
fn lg5_instance_is_filed_into_the_first_module_of_its_definers_ring() {
    let outer_first_inner_generic = "#[ring(outer)]\nmodule tool;\nfn dummy() -> i64 { return 0; }\n\
         module app;\nfn ident<T>(x: T) -> T { return x; }\n\
         pub fn tool_main(input_ptr: i32, input_len: i32) -> i64 { return ident(42); }\n";
    let program = typed("tool.sigil", outer_first_inner_generic);
    assert_eq!(filing_module(&program, "app::ident__i64"), "app");
    let inner_first_outer_generic = "module first;\nfn dummy() -> i64 { return 0; }\n\
         #[ring(outer)]\nmodule tool;\nfn ident<T>(x: T) -> T { return x; }\n\
         pub fn tool_main(input_ptr: i32, input_len: i32) -> i64 { return ident(42); }\n";
    let program = typed("first.sigil", inner_first_outer_generic);
    assert_eq!(filing_module(&program, "tool::ident__i64"), "tool");
    // The FIRST module of the definer's ring, which is not the definer here.
    let two_inner_modules = "#[ring(outer)]\nmodule tool;\nfn dummy() -> i64 { return 0; }\n\
         module other;\nfn d2() -> i64 { return 1; }\n\
         module app;\nfn ident<T>(x: T) -> T { return x; }\n\
         pub fn run() -> i64 { return ident(42); }\n";
    let program = typed("tool.sigil", two_inner_modules);
    assert_eq!(filing_module(&program, "app::ident__i64"), "other");
    let filing = program
        .modules
        .iter()
        .find(|m| m.name == "other")
        .expect("module other");
    assert_eq!(filing.ring, Ring::Inner);
    assert_eq!(
        program
            .instance_homes
            .get("app::ident__i64")
            .map(String::as_str),
        Some("app"),
        "filing is emission placement only; the instance is governed by its definer (LG-4)"
    );
}

/// LG-5, the collision that remains: two modules each define a PUB generic of one name and
/// instantiate it at one type. LG-1 gives both their own instance (`a::ident__i64`,
/// `b::ident__i64`), but a free-fn instance's export name is its bare mangle, so the two
/// instances share one export name and the program fails closed at certification with I013,
/// the certificate's export-name uniqueness rule — the verdict measured on 2026-11-03, pinned
/// as it stands. Definer-qualified export names are the fix (spec §9.1), not taken here.
#[test]
fn lg5_two_pub_definers_with_one_mangle_fail_closed() {
    let src = "module a;\npub fn ident<T>(x: T) -> T { return x; }\npub fn ta() -> i64 { return ident(1); }\n\
         module b;\npub fn ident<T>(x: T) -> i64 { return 99; }\npub fn tb() -> i64 { return ident(2); }\n";
    let program = typed("a.sigil", src);
    assert_eq!(
        functions_containing(&program, "ident__i64"),
        vec!["a::ident__i64".to_string(), "b::ident__i64".to_string()],
        "both generics exist and each module's call resolves its own (LG-1)"
    );
    assert_eq!(codes("a.sigil", src), set(&["I013"]));
}

/// LG-5: a closure lifted inside a cross-module instance is named after the DEFINER, filed
/// into the definer (the prefix rule) and homed under it, while the instance itself files into
/// the first module of the definer's ring.
#[test]
fn lg5_closure_lifted_in_a_cross_module_instance_is_filed_with_its_definer() {
    let src = "module app;\nuse sigil::lib;\npub fn run() -> i64 { return g(1); }\n\
         module lib;\npub fn g<T>(x: T) -> i64 { let f = fn(y: i64) -> i64 { return y + 1; }; return f(1); }\n";
    let program = typed("app.sigil", src);
    assert_eq!(filing_module(&program, "lib::g__i64"), "app");
    let closures = functions_containing(&program, "::__closure_");
    assert_eq!(closures.len(), 1, "one closure is lifted: {closures:?}");
    let closure = &closures[0];
    assert!(
        closure.starts_with("lib::"),
        "the closure carries its definer's prefix, got {closure}"
    );
    assert_eq!(filing_module(&program, closure), "lib");
    assert_eq!(
        program.instance_homes.get(closure).map(String::as_str),
        Some("lib"),
        "the closure is governed by the definer, like the instance"
    );
    assert_eq!(codes("app.sigil", src), BTreeSet::new());
}

// ── LG-6: single-ring filing is unchanged ─────────────────────────────────────

/// LG-6: in a single-ring program the first module of the definer's ring is the first module,
/// so a later module's instance files into `modules[0]` exactly as it always did (MONO-0,
/// `monomorph_differential.rs`).
#[test]
fn lg6_single_ring_instances_keep_their_first_module_filing() {
    let src = "module a;\nfn ida<T>(x: T) -> T { return x; }\npub fn ta() -> i64 { let r: i64 = ida(1); return r; }\n\
         module b;\nfn idb<T>(x: T) -> T { return x; }\npub fn tb() -> i64 { let r: i64 = idb(2); return r; }\n";
    let program = typed("a.sigil", src);
    assert_eq!(filing_module(&program, "a::ida__i64"), "a");
    assert_eq!(filing_module(&program, "b::idb__i64"), "a");
    assert_eq!(
        program
            .instance_homes
            .get("b::idb__i64")
            .map(String::as_str),
        Some("b"),
        "filed in `a`, governed by its definer `b`"
    );
}
