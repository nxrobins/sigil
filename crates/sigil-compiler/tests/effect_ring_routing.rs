//! LG — a generic body is its DEFINER's code (`docs/specs/lexical-generics.md`).
//!
//! A monomorphized instance resolves its names in the module that defines the generic
//! (LG-2 / LG-3), so the ring and trust its security walks run under are the definer's
//! alone (LG-4), and it is emitted in the definer's ring (LG-5). This file pins that
//! against the history it was written for:
//!
//! * BUG-5b (p2b/routing): instances were FILED under `modules[0]` and once CHECKED
//!   there, so whichever module sorted first decided the ring and trust of every
//!   instance — an inner-ring first module exempted an outer-ring generic from the effect
//!   walk (E001 escaped, and a certificate was issued for an FFI chain behind an empty
//!   `tool_main` row), an outer first module let an inner generic call an `extern` past
//!   R003, and a trusted first module lent its E002 authority to an untrusted definer's
//!   `handle Unsafe`. Rounds 1-3 recorded the governing modules beside each instance and
//!   took their fail-closed MEET, because a free-fn body was re-checked in its CALLER's
//!   scope and an impl-method body fell back to the checked module's `use` scope
//!   (SR-019); the meet over-rejected by design.
//! * p2b/tworing: the emission gate `ring_check::check_air_ring_placement` (R007) refused
//!   every lowered call into an instance filed in the other ring — including a same-ring
//!   generic call behind a first module of the other ring (#768).
//!
//! With the body checked in the definer's scope the meet collapses to the definer and the
//! over-rejections SR-019 recorded are gone; with the instance filed into the first module
//! of the definer's ring the R007 refusals are gone. Every expectation is an EXACT code set
//! beside its non-generic twin (SC-P4): the twin shows the detector is live on the same
//! layout, and the generic gets the twin's verdict. A cross-module generic call now needs
//! `use` like any other call (LG-1), so the fixtures that reach a generic across modules
//! import its module, and the rows whose point WAS the bare-name reach are pinned at the
//! twin's T062.

use std::collections::BTreeSet;

use sigil_compiler::{CompileOptions, Diagnostic, compile_project, source::SourceFile};

/// Compile one source file (named after its first module, per M001) and return
/// the exact set of diagnostic codes; empty on acceptance.
fn codes(file: &str, src: &str) -> BTreeSet<String> {
    match compile_project(
        vec![SourceFile::new(file, src)],
        None,
        CompileOptions::default(),
    ) {
        Ok(_) => BTreeSet::new(),
        Err(e) => code_set(e.diagnostics()),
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

/// An outer-ring module whose generic `ident<T>` declares an EMPTY row but calls a
/// `! { NetIO }` callee — an E001 leak inside a monomorphized instance.
const OUTER_GENERIC_FN_LEAK: &str = "#[ring(outer)]\nmodule m;\n\
     effect NetIO;\n\
     fn expensive() -> i64 ! { NetIO } { return 0; }\n\
     fn ident<T>(x: T) -> i64 ! {} { return expensive(); }\n\
     fn boot() -> i64 ! {} { return ident(1); }\n";

/// The same leak inside a generic impl method.
const OUTER_GENERIC_METHOD_LEAK: &str = "#[ring(outer)]\nmodule m;\n\
     effect NetIO;\n\
     fn expensive() -> i64 ! { NetIO } { return 0; }\n\
     record Box<T> { v: T }\n\
     impl Box<T> {\n\
         pub fn go(self: Box<T>) -> i64 ! {} { return expensive(); }\n\
     }\n\
     fn boot() -> i64 ! {} { let b: Box<i64> = Box { v: 1 }; return b.go(); }\n";

/// The non-generic twin of `OUTER_GENERIC_FN_LEAK` (the SC-P4 control).
const OUTER_NONGENERIC_LEAK: &str = "#[ring(outer)]\nmodule m;\n\
     effect NetIO;\n\
     fn expensive() -> i64 ! { NetIO } { return 0; }\n\
     fn boot() -> i64 ! {} { return expensive(); }\n";

/// An unrelated inner-ring module that sorts FIRST (the default ring: no attribute).
const INNER_FIRST: &str = "module first;\nfn dummy() -> i64 { return 0; }\n";

/// An unrelated outer-ring module that sorts FIRST.
const OUTER_FIRST: &str = "#[ring(outer)]\nmodule first;\nfn dummy() -> i64 { return 0; }\n";

/// An inner-ring module whose generic `g<T>` calls an extern directly (R003 in
/// the non-generic form).
const INNER_GENERIC_EXTERN: &str = "module app;\n\
     extern \"C\" fn fs_read(path: i32, path_len: i32) -> i64 ! { FFI, Unsafe };\n\
     fn g<T>(x: T, p: i32, n: i32) -> i64 { let r: i64 @Internal = fs_read(p, n); return 0; }\n\
     fn boot() -> i64 { return g(1, 0, 0); }\n";

/// The non-generic twin of `INNER_GENERIC_EXTERN` (the SC-P4 control).
const INNER_NONGENERIC_EXTERN: &str = "module app;\n\
     extern \"C\" fn fs_read(path: i32, path_len: i32) -> i64 ! { FFI, Unsafe };\n\
     fn g(p: i32, n: i32) -> i64 { let r: i64 @Internal = fs_read(p, n); return 0; }\n\
     fn boot() -> i64 { return g(0, 0); }\n";

/// An outer-ring trusted tool whose `tool_main ! {}` reaches a host `fs_read`
/// through a generic helper with an empty row.
const OUTER_FFI_CHAIN: &str = "#[ring(outer)] #[trusted]\nmodule tool;\n\
     effect FsIO;\n\
     extern \"C\" fn fs_read(path: i32, path_len: i32) -> i64 ! { FFI, Unsafe };\n\
     fn read(path: i32, path_len: i32) -> i64 ! { FsIO, FFI, Unsafe } { let r: i64 @Internal = fs_read(path, path_len); if r < 0 { trap(); } return 0; }\n\
     fn ident<T>(x: T, path: i32, path_len: i32) -> i64 ! {} { return read(path, path_len); }\n\
     pub fn tool_main(input_ptr: i32, input_len: i32) -> i64 ! {} { return ident(1, input_ptr, input_len); }\n";

// ── Baselines: with the generic's own module first, the leak was always caught ──

#[test]
fn outer_generic_leak_is_flagged_when_definer_sorts_first() {
    assert_eq!(codes("m.sigil", OUTER_GENERIC_FN_LEAK), set(&["E001"]));
    assert_eq!(codes("m.sigil", OUTER_GENERIC_METHOD_LEAK), set(&["E001"]));
    assert_eq!(
        codes(
            "m.sigil",
            &format!("{OUTER_GENERIC_FN_LEAK}module second;\nfn dummy() -> i64 {{ return 0; }}\n")
        ),
        set(&["E001"]),
        "an inner module sorting SECOND never masked the leak"
    );
}

// ── LG-4, effect direction: an inner-ring module sorting FIRST decides nothing ─

/// REGRESSION (BUG-5b): an inner-ring module sorting first must not exempt an outer-ring
/// generic FUNCTION's instance from effect checking. Before the fix: no diagnostics at
/// all. The instance is governed by its definer `m`, which is outer-ring.
#[test]
fn inner_first_outer_generic_fn_is_effect_checked() {
    let src = format!("{INNER_FIRST}{OUTER_GENERIC_FN_LEAK}");
    assert_eq!(codes("first.sigil", &src), set(&["E001"]));
}

/// REGRESSION: the same for an outer-ring generic IMPL METHOD's instance. Before
/// the fix: no diagnostics at all.
#[test]
fn inner_first_outer_generic_impl_method_is_effect_checked() {
    let src = format!("{INNER_FIRST}{OUTER_GENERIC_METHOD_LEAK}");
    assert_eq!(codes("first.sigil", &src), set(&["E001"]));
}

/// REGRESSION: the FFI chain (`tool_main ! {}` -> generic `! {}` -> `read ! { FsIO,
/// FFI, Unsafe }` -> extern) is rejected with exactly E001, so NO certificate can
/// be issued for it (a certificate exists only on the `Ok` arm of the compile).
/// Before the fix: accepted, certificate issued with `effects_required`
/// `[FFI, FsIO, Unsafe]` behind an empty `tool_main` row.
#[test]
fn inner_first_outer_ffi_chain_rejects_without_certificate() {
    let src = format!("{INNER_FIRST}{OUTER_FFI_CHAIN}");
    let result = compile_project(
        vec![SourceFile::new("first.sigil", &src)],
        None,
        CompileOptions::default(),
    );
    let err =
        result.expect_err("the FFI chain must be rejected — an Ok here would carry a certificate");
    let got: BTreeSet<String> = err
        .diagnostics()
        .iter()
        .map(|d| d.code().as_str().to_string())
        .collect();
    assert_eq!(got, set(&["E001"]));
    // The control: the identical tool WITHOUT the inner module in front was always
    // rejected the same way.
    assert_eq!(codes("tool.sigil", OUTER_FFI_CHAIN), set(&["E001"]));
}

// ── LG-4, ring direction: an outer-ring module sorting FIRST decides nothing ───

/// REGRESSION (BUG-5b): an outer-ring module sorting first must not let an inner-ring
/// generic's instance call an extern past R003. Before the fix: no diagnostics.
/// The expected set is exactly what the non-generic twin emits (measured, not
/// assumed — see `nongeneric_twins_prove_the_detectors_fire`).
#[test]
fn outer_first_inner_generic_extern_call_is_r003() {
    let src = format!("{OUTER_FIRST}{INNER_GENERIC_EXTERN}");
    assert_eq!(codes("first.sigil", &src), set(&["R003"]));
}

// ── SC-P4: the detectors fire on the same layouts for NON-generic code ────────

/// The non-generic twins compile under the SAME module layouts and are rejected
/// with the SAME exact sets — proving E001/R003 are live detectors on these
/// layouts and the generic escapes above were routing, not scope.
#[test]
fn nongeneric_twins_prove_the_detectors_fire() {
    assert_eq!(
        codes(
            "first.sigil",
            &format!("{INNER_FIRST}{OUTER_NONGENERIC_LEAK}")
        ),
        set(&["E001"]),
        "inner-first + outer NON-generic leak"
    );
    assert_eq!(
        codes(
            "first.sigil",
            &format!("{OUTER_FIRST}{INNER_NONGENERIC_EXTERN}")
        ),
        set(&["R003"]),
        "outer-first + inner NON-generic extern call"
    );
    assert_eq!(
        codes("app.sigil", INNER_NONGENERIC_EXTERN),
        set(&["R003"]),
        "inner NON-generic extern call, single module"
    );
}

// ── LG-4, trust direction: the DEFINER's trust, never the caller's ─────────────

/// An UNTRUSTED outer module whose generic `danger<T>` uses `handle Unsafe`, instantiated
/// from a TRUSTED outer module via `use`. Before LG-5 the instance was named
/// `user::danger__i64` (the calling module's prefix), so a drain that filed by name prefix
/// alone would have checked the untrusted body under the trusted caller.
const UNTRUSTED_GENERIC_HANDLE_UNSAFE: &str = "#[ring(outer)]\nmodule defs;\n\
     pub fn danger<T>(x: T) -> i64 ! {} { handle Unsafe { let _x: i64 = 1; }; return 0; }\n";

const TRUSTED_USER_OF_DEFS: &str = "#[ring(outer)] #[trusted]\nmodule user;\n\
     use sigil::defs;\n\
     fn boot() -> i64 ! {} { return danger(1); }\n";

/// REGRESSION (found while fixing the routing): the instance of an untrusted module's generic
/// is E002-checked under the DEFINER's trust, not under the trusted caller's — exactly E002.
#[test]
fn use_imported_generic_is_checked_under_definer_trust() {
    let src = format!("{UNTRUSTED_GENERIC_HANDLE_UNSAFE}{TRUSTED_USER_OF_DEFS}");
    assert_eq!(codes("defs.sigil", &src), set(&["E002"]));
}

/// SC-P4 controls for the trust direction: the non-generic twin through the same `use`, and
/// the generic instantiated from its OWN untrusted module, are both exactly E002.
#[test]
fn nongeneric_and_same_module_twins_prove_e002_fires() {
    let nongeneric = "#[ring(outer)]\nmodule defs;\n\
         pub fn danger(x: i64) -> i64 ! {} { handle Unsafe { let _x: i64 = 1; }; return 0; }\n";
    assert_eq!(
        codes("defs.sigil", &format!("{nongeneric}{TRUSTED_USER_OF_DEFS}")),
        set(&["E002"]),
        "NON-generic untrusted `handle Unsafe` called from a trusted module via `use`"
    );
    let same_module = format!(
        "{UNTRUSTED_GENERIC_HANDLE_UNSAFE}fn boot() -> i64 ! {{}} {{ return danger(1); }}\n"
    );
    assert_eq!(
        codes("defs.sigil", &same_module),
        set(&["E002"]),
        "generic instantiated from its own untrusted module"
    );
}

/// A TRUSTED module's generic that uses `handle Unsafe`.
const TRUSTED_GENERIC_HANDLE_UNSAFE: &str = "#[ring(outer)] #[trusted]\nmodule defs;\n\
     pub fn danger<T>(x: T) -> i64 ! {} { handle Unsafe { let _x: i64 = 1; }; return 0; }\n";

const UNTRUSTED_USER_OF_DEFS: &str = "#[ring(outer)]\nmodule user;\n\
     use sigil::defs;\n\
     fn boot() -> i64 ! {} { return danger(1); }\n";

/// LG-4 (closes SR-019's first over-rejection): a TRUSTED module's generic `handle Unsafe`
/// is ACCEPTED from an UNTRUSTED caller in both module orders, exactly as its non-generic
/// twin is — the body resolves names in the trusted definer's scope alone, so the caller
/// lends and borrows nothing. BUG-5b round 3 rejected both layouts with E002 because the body
/// was re-checked in the caller's scope and the meet was untrusted. The detector is live:
/// `use_imported_generic_is_checked_under_definer_trust` is the same program with the
/// trust attribute moved, and it is exactly E002.
#[test]
fn trusted_generic_handle_unsafe_is_accepted_from_an_untrusted_caller() {
    assert_eq!(
        codes(
            "defs.sigil",
            &format!("{TRUSTED_GENERIC_HANDLE_UNSAFE}{UNTRUSTED_USER_OF_DEFS}")
        ),
        BTreeSet::new(),
        "trusted definer first, untrusted caller"
    );
    assert_eq!(
        codes(
            "user.sigil",
            &format!("{UNTRUSTED_USER_OF_DEFS}{TRUSTED_GENERIC_HANDLE_UNSAFE}")
        ),
        BTreeSet::new(),
        "untrusted caller first"
    );
    let trusted_user = UNTRUSTED_USER_OF_DEFS.replace(
        "#[ring(outer)]\nmodule user;",
        "#[ring(outer)] #[trusted]\nmodule user;",
    );
    assert_eq!(
        codes(
            "defs.sigil",
            &format!("{TRUSTED_GENERIC_HANDLE_UNSAFE}{trusted_user}")
        ),
        BTreeSet::new(),
        "control: a trusted caller is accepted too"
    );
    let nongeneric = TRUSTED_GENERIC_HANDLE_UNSAFE.replace("danger<T>(x: T)", "danger(x: i64)");
    assert_ne!(
        nongeneric, TRUSTED_GENERIC_HANDLE_UNSAFE,
        "the rewrite must reach the generic"
    );
    assert_eq!(
        codes(
            "defs.sigil",
            &format!("{nongeneric}{UNTRUSTED_USER_OF_DEFS}")
        ),
        BTreeSet::new(),
        "SC-P4: the non-generic twin is accepted from the untrusted caller"
    );
}

/// A TRUSTED module's generic METHOD that uses `handle Unsafe`.
const TRUSTED_GENERIC_METHOD_HANDLE_UNSAFE: &str = "#[ring(outer)] #[trusted]\nmodule defs;\n\
     record Box<T> { v: T }\n\
     impl Box<T> {\n\
     pub fn go(self: Box<T>) -> i64 ! {} { handle Unsafe { let _x: i64 = 1; }; return 0; }\n\
     }\n";

const UNTRUSTED_METHOD_CALLER: &str = "#[ring(outer)]\nmodule user;\n\
     use sigil::defs;\n\
     pub fn boot() -> i64 ! {} { let b: Box<i64> = Box { v: 1 }; return b.go(); }\n";

const TRUSTED_METHOD_CALLER: &str = "#[ring(outer)] #[trusted]\nmodule good;\n\
     use sigil::defs;\n\
     pub fn a() -> i64 ! {} { let b: Box<i64> = Box { v: 2 }; return b.go(); }\n";

/// LG-4 (closes SR-019's first-instantiator order dependence): a trusted generic METHOD's
/// `handle Unsafe` is accepted whichever module's call creates the instance. Under the meet
/// the instance kept its FIRST instantiator's home, so the untrusted module's call creating
/// it was E002 and a trusted module's call coming first was accepted — the verdict depended
/// on check order. The non-generic method twin was always accepted from the untrusted module.
#[test]
fn trusted_generic_method_handle_unsafe_is_accepted_whoever_instantiates_it() {
    let defs = TRUSTED_GENERIC_METHOD_HANDLE_UNSAFE;
    assert_eq!(
        codes("defs.sigil", &format!("{defs}{UNTRUSTED_METHOD_CALLER}")),
        BTreeSet::new(),
        "untrusted caller only"
    );
    assert_eq!(
        codes(
            "defs.sigil",
            &format!("{defs}{UNTRUSTED_METHOD_CALLER}{TRUSTED_METHOD_CALLER}")
        ),
        BTreeSet::new(),
        "the untrusted module's call creates the instance"
    );
    assert_eq!(
        codes(
            "defs.sigil",
            &format!("{defs}{TRUSTED_METHOD_CALLER}{UNTRUSTED_METHOD_CALLER}")
        ),
        BTreeSet::new(),
        "a trusted module's call creates the instance first"
    );
    let twin = format!("{defs}{UNTRUSTED_METHOD_CALLER}")
        .replace("record Box<T> { v: T }", "record Box { v: i64 }")
        .replace("impl Box<T>", "impl Box")
        .replace("self: Box<T>", "self: Box")
        .replace("let b: Box<i64>", "let b: Box");
    assert_eq!(
        codes("defs.sigil", &twin),
        BTreeSet::new(),
        "control: the non-generic method twin is accepted from the untrusted module"
    );
    let untrusted_defs = defs.replace(
        "#[ring(outer)] #[trusted]\nmodule defs;",
        "#[ring(outer)]\nmodule defs;",
    );
    assert_ne!(untrusted_defs, defs, "the rewrite must reach the attribute");
    assert_eq!(
        codes(
            "defs.sigil",
            &format!("{untrusted_defs}{TRUSTED_METHOD_CALLER}")
        ),
        set(&["E002"]),
        "SC-P4: with the DEFINER untrusted the same method is exactly E002 from a trusted caller"
    );
}

/// The trusted FFI wrapper the programs below reach the host through. Since R008 an untrusted
/// module cannot declare an `extern` itself, so each untrusted helper calls this instead; it
/// still carries `{ FFI, Unsafe }` in its own row.
const TRUSTED_IO: &str = "#[ring(outer)] #[trusted]\nmodule io;\n\
     extern \"C\" fn fs_read(path: i32, path_len: i32) -> i64 ! { FFI, Unsafe };\n\
     pub fn read_at(p: i32, n: i32) -> i64 ! { FFI, Unsafe } { let r: i64 @Internal = fs_read(p, n); return 0; }\n";

/// An untrusted caller with its OWN `helper` (FFI through the trusted `io` wrapper), calling a
/// trusted module's generic whose `handle Unsafe { handle FFI { .. } }` names `helper`.
const SHADOWING_USER: &str = "#[ring(outer)]\nmodule user;\n\
     use sigil::defs;\n\
     use sigil::io;\n\
     fn helper() -> i64 ! { FFI, Unsafe } { let r: i64 = io::read_at(0, 0); return 777; }\n\
     pub fn boot() -> i64 ! {} { return danger(1); }\n";

const SHADOWED_TRUSTED_DEFS: &str = "#[ring(outer)] #[trusted]\nmodule defs;\n\
     fn helper() -> i64 ! { FFI, Unsafe } { return 111; }\n\
     pub fn danger<T>(x: T) -> i64 ! {} { handle Unsafe { handle FFI { let r: i64 = helper(); }; }; return 0; }\n";

/// LG-2: the generic body's `helper()` is the DEFINER's `helper`, whoever instantiates it,
/// in both module orders — so the trusted definer's own helper runs under its own trust
/// (accepted), and the caller's same-named helper is never reached. BUG-5b round 3 pinned
/// E002 here: the body was re-checked in the caller's scope, where `helper` was the caller's
/// FFI wrapper, and the meet was untrusted. The detector is live: remove the definer's
/// `helper` and the body's call is exactly T062 in both orders (the caller's `helper` is not
/// visible), as the non-generic twin's is.
#[test]
fn caller_scope_helper_never_reaches_a_generic_body() {
    assert_eq!(
        codes(
            "user.sigil",
            &format!("{SHADOWING_USER}{SHADOWED_TRUSTED_DEFS}{TRUSTED_IO}")
        ),
        BTreeSet::new(),
        "untrusted caller first: the definer's helper under the definer's trust"
    );
    assert_eq!(
        codes(
            "defs.sigil",
            &format!("{SHADOWED_TRUSTED_DEFS}{SHADOWING_USER}{TRUSTED_IO}")
        ),
        BTreeSet::new(),
        "trusted definer first"
    );
    let trusted_user = SHADOWING_USER.replace(
        "#[ring(outer)]\nmodule user;",
        "#[ring(outer)] #[trusted]\nmodule user;",
    );
    assert_eq!(
        codes(
            "user.sigil",
            &format!("{trusted_user}{SHADOWED_TRUSTED_DEFS}{TRUSTED_IO}")
        ),
        BTreeSet::new(),
        "control: caller trusted too"
    );
    // Review repro `shadow` (BUG-5b round 2): the trusted definer first, the untrusted caller's
    // own `helper` shadowing the definer's — accepted, because nothing is shadowed: the body
    // never sees the caller's names.
    let shadow_defs_first = "#[ring(outer)] #[trusted]\nmodule defs;\n\
         fn helper() -> i64 ! { Unsafe } { return 111; }\n\
         pub fn danger<T>(x: T) -> i64 ! {} { handle Unsafe { let r: i64 = helper(); }; return 0; }\n\
         #[ring(outer)]\nmodule user;\n\
         use sigil::defs;\n\
         fn helper() -> i64 ! { Unsafe } { return 777; }\n\
         pub fn boot() -> i64 ! {} { return danger(1); }\n";
    assert_eq!(
        codes("defs.sigil", shadow_defs_first),
        BTreeSet::new(),
        "review repro `shadow`: the definer's helper, not the caller's"
    );
    // The detector: without a `helper` of its own the definer's body resolves nothing — the
    // caller's `helper` is invisible to it.
    let helperless_defs =
        SHADOWED_TRUSTED_DEFS.replace("fn helper() -> i64 ! { FFI, Unsafe } { return 111; }\n", "");
    assert_ne!(
        helperless_defs, SHADOWED_TRUSTED_DEFS,
        "the rewrite must remove the definer's helper"
    );
    assert_eq!(
        codes(
            "user.sigil",
            &format!("{SHADOWING_USER}{helperless_defs}{TRUSTED_IO}")
        ),
        set(&["T062"]),
        "untrusted caller first: the caller's helper is not in the body's scope"
    );
    assert_eq!(
        codes(
            "defs.sigil",
            &format!("{helperless_defs}{SHADOWING_USER}{TRUSTED_IO}")
        ),
        set(&["T062"]),
        "trusted definer first: same"
    );
    let nongeneric = helperless_defs.replace("danger<T>(x: T)", "danger(x: i64)");
    assert_ne!(
        nongeneric, helperless_defs,
        "the rewrite must reach the generic"
    );
    assert_eq!(
        codes(
            "defs.sigil",
            &format!("{nongeneric}{SHADOWING_USER}{TRUSTED_IO}")
        ),
        set(&["T062"]),
        "SC-P4: the non-generic twin resolves `helper` in its own module only"
    );
}

/// A trusted module whose generic IMPL METHOD names `helper`, which the module does not
/// define, instantiated by an untrusted caller that imports an `evil` module exporting one.
const EVIL_HELPER: &str = "#[ring(outer)]\nmodule evil;\n\
     use sigil::io;\n\
     pub fn helper() -> i64 ! { FFI, Unsafe } { let r: i64 = io::read_at(0, 0); return 777; }\n";

const TRUSTED_GENERIC_METHOD_CALLS_HELPER: &str = "#[ring(outer)] #[trusted]\nmodule defs;\n\
     record Box<T> { v: T }\n\
     impl Box<T> {\n\
         pub fn go(self: Box<T>) -> i64 ! {} { handle Unsafe { handle FFI { let r: i64 = helper(); }; }; return 0; }\n\
     }\n";

const UNTRUSTED_USER_OF_BOX: &str = "#[ring(outer)]\nmodule user;\n\
     use sigil::defs;\n\
     use sigil::evil;\n\
     pub fn boot() -> i64 ! {} { let b: Box<i64> = Box { v: 1 }; return b.go(); }\n";

/// LG-3: an impl-method body resolves single-segment callees against its DEFINER's `use`
/// scope only. `defs` has no `helper` and imports nothing, so the call is exactly T062 in both
/// module orders — the non-generic twin's verdict. Before LG-3 the body fell back to the
/// CHECKED module's `use` scope, reached `evil::helper` through the untrusted caller's
/// import, and the meet rejected it with E002 (main `ae026aec` accepted the definer-first
/// layout and ran the untrusted helper under the trusted definer's `handle`).
#[test]
fn impl_method_body_resolves_only_in_its_definers_scope() {
    assert_eq!(
        codes(
            "defs.sigil",
            &format!(
                "{TRUSTED_GENERIC_METHOD_CALLS_HELPER}{UNTRUSTED_USER_OF_BOX}{EVIL_HELPER}{TRUSTED_IO}"
            )
        ),
        set(&["T062"]),
        "trusted definer first"
    );
    assert_eq!(
        codes(
            "user.sigil",
            &format!(
                "{UNTRUSTED_USER_OF_BOX}{TRUSTED_GENERIC_METHOD_CALLS_HELPER}{EVIL_HELPER}{TRUSTED_IO}"
            )
        ),
        set(&["T062"]),
        "untrusted caller first"
    );
    let nongeneric_defs = TRUSTED_GENERIC_METHOD_CALLS_HELPER
        .replace("record Box<T> { v: T }", "record Box { v: i64 }")
        .replace("impl Box<T>", "impl Box")
        .replace("self: Box<T>", "self: Box");
    let nongeneric_user = UNTRUSTED_USER_OF_BOX.replace("Box<i64>", "Box");
    assert_eq!(
        codes(
            "defs.sigil",
            &format!("{nongeneric_defs}{nongeneric_user}{EVIL_HELPER}{TRUSTED_IO}")
        ),
        set(&["T062"]),
        "SC-P4: the non-generic twin resolves `helper` in its own module only"
    );
    // Control: give the DEFINER the import, and the trusted method's `handle` discharges the
    // untrusted helper's row under the definer's own trust — accepted in both orders, which is
    // what `use sigil::evil` in a trusted module means.
    let importing_defs = TRUSTED_GENERIC_METHOD_CALLS_HELPER
        .replace("module defs;\n", "module defs;\nuse sigil::evil;\n");
    assert_ne!(
        importing_defs, TRUSTED_GENERIC_METHOD_CALLS_HELPER,
        "the rewrite must add the import"
    );
    assert_eq!(
        codes(
            "defs.sigil",
            &format!("{importing_defs}{UNTRUSTED_USER_OF_BOX}{EVIL_HELPER}{TRUSTED_IO}")
        ),
        BTreeSet::new(),
        "control: the definer's own import is what the body sees"
    );
}

// ── LG-5: an instance is emitted in its definer's ring, whatever sorts first ───

/// An outer-ring generic that DECLARES the effect it uses is accepted with the inner
/// module first: the fix rejects only the leak, not the layout. Under p2b/tworing the
/// instance was filed under the inner first module while its caller `boot` was outer, so
/// the pipeline refused the program at emission with R007 (#768); it now files into `m`,
/// the first outer-ring module, and compiles end to end.
#[test]
fn outer_generic_declaring_its_effect_is_accepted() {
    let src = format!(
        "{INNER_FIRST}#[ring(outer)]\nmodule m;\n\
         effect NetIO;\n\
         fn expensive() -> i64 ! {{ NetIO }} {{ return 0; }}\n\
         fn ident<T>(x: T) -> i64 ! {{ NetIO }} {{ return expensive(); }}\n\
         fn boot() -> i64 ! {{ NetIO }} {{ return ident(1); }}\n"
    );
    assert_eq!(codes("first.sigil", &src), BTreeSet::new());
}

// ── The MIRROR layout: an INNER-ring definer with an outer module sorting first ──
//
// The inner-ring exemption from the effect walk follows the DEFINER (LG-4): an inner-ring
// generic instantiated from its own module is exempt exactly as its non-generic twin,
// whatever module sorts first, and is emitted in the inner ring (LG-5) — no R007. An outer
// module can reach an inner generic only through `use`, and then the call is cross-ring
// (R004, LG-1); the bare-name reach that BUG-5b's review repros rode is T062.

/// An INNER-ring (default) module whose generic leaks `NetIO` past an empty row,
/// instantiated from its own module, with an unrelated outer-ring module first.
const INNER_DEFINER_GENERIC_LEAK: &str = "module app;\n\
     effect NetIO;\n\
     fn expensive() -> i64 ! { NetIO } { return 0; }\n\
     fn g<T>(x: T) -> i64 ! {} { return expensive(); }\n\
     fn boot() -> i64 ! {} { return g(1); }\n";

/// The non-generic twin of `INNER_DEFINER_GENERIC_LEAK`.
const INNER_DEFINER_NONGENERIC_LEAK: &str = "module app;\n\
     effect NetIO;\n\
     fn expensive() -> i64 ! { NetIO } { return 0; }\n\
     fn g(x: i64) -> i64 ! {} { return expensive(); }\n\
     fn boot() -> i64 ! {} { return g(1); }\n";

/// An INNER-ring module whose generic uses `handle Unsafe`, instantiated from its
/// own module, with an outer-ring module first.
const INNER_DEFINER_GENERIC_UNSAFE: &str = "module app;\n\
     fn g<T>(x: T) -> i64 ! {} { handle Unsafe { let _x: i64 = 1; }; return 0; }\n\
     fn boot() -> i64 ! {} { return g(1); }\n";

/// The non-generic twin of `INNER_DEFINER_GENERIC_UNSAFE`.
const INNER_DEFINER_NONGENERIC_UNSAFE: &str = "module app;\n\
     fn g(x: i64) -> i64 ! {} { handle Unsafe { let _x: i64 = 1; }; return 0; }\n\
     fn boot() -> i64 ! {} { return g(1); }\n";

/// An inner-ring generic `g<T>` that calls a function it does not define — the
/// name exists only in an OUTER caller's scope.
const INNER_GENERIC_CALLS_CALLER_NET: &str = "module app;\n\
     fn g<T>(x: T) -> i64 { return net(); }\n";

/// The outer-ring caller of `INNER_GENERIC_CALLS_CALLER_NET`, sorting first, calling `g` by
/// bare name with no `use`.
const OUTER_NET_CALLER: &str = "#[ring(outer)]\nmodule first;\n\
     effect NetIO;\n\
     fn net() -> i64 ! { NetIO } { return 0; }\n\
     fn boot() -> i64 ! {} { return g(1); }\n";

/// Review repro `inner-gen-ffi-chain`: a trusted outer tool's `tool_main ! {}` tries to reach
/// its own `read ! { FsIO, FFI, Unsafe }` through an INNER-ring generic whose body names
/// `read` — by a bare call to a private generic of another module.
const TOOL_THROUGH_INNER_GENERIC: &str = "#[ring(outer)] #[trusted]\nmodule tool;\n\
     effect FsIO;\n\
     extern \"C\" fn fs_read(path: i32, path_len: i32) -> i64 ! { FFI, Unsafe };\n\
     fn read(path: i32, path_len: i32) -> i64 ! { FsIO, FFI, Unsafe } { let r: i64 @Internal = fs_read(path, path_len); if r < 0 { trap(); } return 0; }\n\
     pub fn tool_main(input_ptr: i32, input_len: i32) -> i64 ! {} { return g(1, input_ptr, input_len); }\n\
     module app;\n\
     fn g<T>(x: T, p: i32, n: i32) -> i64 { return read(p, n); }\n";

/// LG-4/LG-5: an inner-ring generic instantiated from its own module is exempt from the
/// effect walk as its non-generic twin is, and with an outer module first it now compiles
/// END TO END (the instance is emitted in the inner ring; p2b/tworing refused it with R007,
/// main `ae026aec` with E001 — both filing artifacts). The review repros that reached the
/// generic from an OUTER module by bare name (`inner-gen-calls-outer-net`, the FFI chain
/// `inner-gen-ffi-chain`) are exactly T062 now (LG-1): a private generic of another module
/// is not in scope, so the body is never built, let alone walked. SC-P4: the outer-ring
/// definer on the same layout is E001.
#[test]
fn inner_ring_generic_exemption_follows_its_definer() {
    assert_eq!(
        codes(
            "first.sigil",
            &format!("{OUTER_FIRST}{INNER_DEFINER_GENERIC_LEAK}")
        ),
        BTreeSet::new(),
        "inner definer instantiated from its own inner module: exempt, emitted in the inner ring"
    );
    assert_eq!(
        codes(
            "first.sigil",
            &format!("{OUTER_FIRST}{INNER_DEFINER_NONGENERIC_LEAK}")
        ),
        BTreeSet::new(),
        "the non-generic twin is exempt too"
    );
    assert_eq!(
        codes(
            "first.sigil",
            &format!("{OUTER_NET_CALLER}{INNER_GENERIC_CALLS_CALLER_NET}")
        ),
        set(&["T062"]),
        "an outer module's bare call to another module's private generic does not resolve (LG-1)"
    );
    assert_eq!(
        codes(
            "first.sigil",
            &format!(
                "{OUTER_NET_CALLER}{}",
                INNER_GENERIC_CALLS_CALLER_NET.replace("fn g<T>(x: T)", "fn g(x: i64)")
            )
        ),
        set(&["T062"]),
        "its non-generic twin does not resolve either"
    );
    // The reach `use` grants is a cross-ring call, refused where the twin is refused.
    let pub_generic = INNER_GENERIC_CALLS_CALLER_NET.replace("fn g<T>", "pub fn g<T>");
    let importing_caller =
        OUTER_NET_CALLER.replace("module first;\n", "module first;\nuse sigil::app;\n");
    assert_ne!(pub_generic, INNER_GENERIC_CALLS_CALLER_NET);
    assert_ne!(importing_caller, OUTER_NET_CALLER);
    assert_eq!(
        codes("first.sigil", &format!("{importing_caller}{pub_generic}")),
        set(&["R004"]),
        "with `use`, the outer caller's call into the inner generic is a cross-ring call (LG-1)"
    );
    // The twin's body is always checked (a non-generic fn is not instantiated), so it must
    // resolve on its own: only the call site is under test here.
    let pub_twin = pub_generic.replace(
        "fn g<T>(x: T) -> i64 { return net(); }",
        "fn g(x: i64) -> i64 { return 0; }",
    );
    assert_ne!(pub_twin, pub_generic, "the rewrite must reach the generic");
    assert_eq!(
        codes("first.sigil", &format!("{importing_caller}{pub_twin}")),
        set(&["R004"]),
        "SC-P4: the non-generic twin with `use` is the same cross-ring call"
    );
    let result = compile_project(
        vec![SourceFile::new("tool.sigil", TOOL_THROUGH_INNER_GENERIC)],
        None,
        CompileOptions::default(),
    );
    let err = result.expect_err(
        "the FFI chain through an inner generic must be rejected — an Ok would carry a certificate",
    );
    let got: BTreeSet<String> = err
        .diagnostics()
        .iter()
        .map(|d| d.code().as_str().to_string())
        .collect();
    assert_eq!(
        got,
        set(&["T062"]),
        "FFI chain through an inner generic: the tool's bare call does not resolve"
    );
    assert_eq!(
        codes(
            "first.sigil",
            &format!("{OUTER_FIRST}{OUTER_GENERIC_FN_LEAK}")
        ),
        set(&["E001"]),
        "SC-P4: move the SAME generic leak to an OUTER-ring definer and E001 fires"
    );
}

/// An inner-ring generic that discharges FFI and Unsafe around `rd`, a name only
/// its OUTER, UNTRUSTED caller defines.
const INNER_GENERIC_HANDLES_CALLER_FFI: &str = "module app;\n\
     fn g<T>(x: T, p: i32, n: i32) -> i64 { handle Unsafe { handle FFI { let r: i64 = rd(p, n); }; }; return 0; }\n";

/// The untrusted outer caller of `INNER_GENERIC_HANDLES_CALLER_FFI`, calling `g` by bare name.
const UNTRUSTED_FFI_CALLER: &str = "#[ring(outer)]\nmodule first;\n\
     use sigil::io;\n\
     fn rd(p: i32, n: i32) -> i64 ! { FFI, Unsafe } { let r: i64 = io::read_at(p, n); return 0; }\n\
     pub fn boot(p: i32, n: i32) -> i64 ! {} { return g(1, p, n); }\n";

/// LG-4/LG-5: an inner-ring generic's `handle Unsafe` holds authority as its non-generic
/// twin's does — exempt when instantiated from its own inner module, in both module orders
/// and end to end (p2b/tworing: R007; main: E002). The review repro
/// `untrusted-ffi-via-inner-gen`, an untrusted outer module discharging FFI through the
/// inner generic by a bare call, is exactly T062 in both orders (LG-1): the call does not
/// resolve. SC-P4: the outer-ring definer on the same layout is E002.
#[test]
fn inner_ring_generic_handle_unsafe_follows_its_definer() {
    assert_eq!(
        codes(
            "first.sigil",
            &format!("{OUTER_FIRST}{INNER_DEFINER_GENERIC_UNSAFE}")
        ),
        BTreeSet::new(),
        "inner definer instantiated from its own inner module: exempt, emitted in the inner ring"
    );
    assert_eq!(
        codes(
            "first.sigil",
            &format!("{OUTER_FIRST}{INNER_DEFINER_NONGENERIC_UNSAFE}")
        ),
        BTreeSet::new(),
        "the non-generic twin is exempt too"
    );
    let inner_generic_unsafe = "module app;\n\
         fn g<T>(x: T) -> i64 { handle Unsafe { let _x: i64 = 1; }; return 0; }\n";
    let untrusted_outer_caller = "#[ring(outer)]\nmodule first;\n\
         fn boot() -> i64 ! {} { return g(1); }\n";
    assert_eq!(
        codes(
            "first.sigil",
            &format!("{untrusted_outer_caller}{inner_generic_unsafe}")
        ),
        set(&["T062"]),
        "inner definer, untrusted OUTER caller by bare name: not in scope"
    );
    assert_eq!(
        codes(
            "first.sigil",
            &format!("{UNTRUSTED_FFI_CALLER}{INNER_GENERIC_HANDLES_CALLER_FFI}{TRUSTED_IO}")
        ),
        set(&["T062"]),
        "review repro `untrusted-ffi-via-inner-gen`, caller first"
    );
    assert_eq!(
        codes(
            "app.sigil",
            &format!("{INNER_GENERIC_HANDLES_CALLER_FFI}{UNTRUSTED_FFI_CALLER}{TRUSTED_IO}")
        ),
        set(&["T062"]),
        "review repro `untrusted-ffi-via-inner-gen`, definer first"
    );
    let outer_definer =
        INNER_DEFINER_GENERIC_UNSAFE.replace("module app;", "#[ring(outer)]\nmodule app;");
    assert_eq!(
        codes("first.sigil", &format!("{OUTER_FIRST}{outer_definer}")),
        set(&["E002"]),
        "SC-P4: move the SAME generic `handle Unsafe` to an OUTER-ring definer and E002 fires"
    );
}

/// An outer-ring trusted generic calling `fs_read`, a name only its INNER-ring
/// caller declares (as an extern); `defs` declares none.
const OUTER_GENERIC_CALLS_CALLER_EXTERN: &str = "#[ring(outer)] #[trusted]\nmodule defs;\n\
     pub fn og<T>(x: T, p: i32, n: i32) -> i64 ! { FFI, Unsafe } { let r: i64 @Internal = fs_read(p, n); return 0; }\n";

/// The inner-ring caller of `OUTER_GENERIC_CALLS_CALLER_EXTERN`, by bare name.
const INNER_EXTERN_CALLER: &str = "module app;\n\
     extern \"C\" fn fs_read(path: i32, path_len: i32) -> i64 ! { FFI, Unsafe };\n\
     fn boot() -> i64 { return og(1, 0, 0); }\n";

/// LG-1/LG-2: an inner module cannot route its extern through an outer generic. By bare name
/// the generic is not in scope (T062, both orders). With `use` the call is cross-ring (R004,
/// both orders), refused before the body is ever built — and had it been built, `fs_read`
/// would resolve in `defs`' scope, where it does not exist. BUG-5b round 3 pinned R003 here,
/// the meet's verdict on a body that resolved the inner caller's extern.
#[test]
fn outer_generic_cannot_reach_an_inner_callers_extern() {
    assert_eq!(
        codes(
            "defs.sigil",
            &format!("{OUTER_GENERIC_CALLS_CALLER_EXTERN}{INNER_EXTERN_CALLER}")
        ),
        set(&["T062"]),
        "outer definer first, bare call"
    );
    assert_eq!(
        codes(
            "app.sigil",
            &format!("{INNER_EXTERN_CALLER}{OUTER_GENERIC_CALLS_CALLER_EXTERN}")
        ),
        set(&["T062"]),
        "inner caller first, bare call"
    );
    let importing = INNER_EXTERN_CALLER.replace("module app;\n", "module app;\nuse sigil::defs;\n");
    assert_ne!(
        importing, INNER_EXTERN_CALLER,
        "the rewrite must add the import"
    );
    assert_eq!(
        codes(
            "defs.sigil",
            &format!("{OUTER_GENERIC_CALLS_CALLER_EXTERN}{importing}")
        ),
        set(&["R004"]),
        "with `use`: a cross-ring call, outer definer first"
    );
    assert_eq!(
        codes(
            "app.sigil",
            &format!("{importing}{OUTER_GENERIC_CALLS_CALLER_EXTERN}")
        ),
        set(&["R004"]),
        "with `use`: a cross-ring call, inner caller first"
    );
    // SC-P4: the non-generic twin. `defs` gets its own extern so the twin's body resolves and
    // the only difference between the programs is the call site.
    let own_extern = "#[ring(outer)] #[trusted]\nmodule defs;\n\
         extern \"C\" fn fs_read(path: i32, path_len: i32) -> i64 ! { FFI, Unsafe };\n";
    let generic_with_extern = OUTER_GENERIC_CALLS_CALLER_EXTERN
        .replace("#[ring(outer)] #[trusted]\nmodule defs;\n", own_extern);
    let twin =
        generic_with_extern.replace("og<T>(x: T, p: i32, n: i32)", "og(x: i64, p: i32, n: i32)");
    assert_ne!(
        twin, generic_with_extern,
        "the rewrite must reach the generic"
    );
    for (label, defs) in [
        ("generic", &generic_with_extern),
        ("non-generic twin", &twin),
    ] {
        assert_eq!(
            codes("defs.sigil", &format!("{defs}{importing}")),
            set(&["R004"]),
            "{label}: an inner module calling an outer function it imports is R004"
        );
    }
}

// ── LG-4, ring consumer: R001 and R002 ride the governing context ──────────────
//
// `ring_check` keys R001 and R002 (the outer-ring cap rules) on the same
// `governing_context` as R003, so an outer-ring generic's instance filed under an
// inner-ring `modules[0]` does not escape them, and an inner-ring generic instantiated
// from its own inner module does not pick up the outer rules from an unrelated outer
// first module. Measured against main `ae026aec`: the generic rows below were `{}` and
// `{R001}`/`{R002}` there respectively (a filing artifact); each equals its non-generic
// twin now, end to end (p2b/tworing refused the inner same-module rows with R007).

/// Outer-ring module binding an OWNED cap in `g` (R001's `let` channel). `mk` is
/// generic in both twins so only `g` differs between them.
const R001_OWNED_LET: &str = "#[ring(outer)]\nmodule app;\n\
     cap type Tool { use_tool }\n\
     fn mk<U>(u: U) -> Tool ! {} { return mk(u); }\n\
     {G} ! {} { let c: Tool = mk(x); return 0; }\n\
     fn boot() -> i64 ! {} { return g(1); }\n";

/// Outer-ring module whose `g` returns a closure type carrying a cap REFERENCE (the
/// R002 channel that reaches `ring_check`).
const R002_REF_RET: &str = "#[ring(outer)]\nmodule app;\n\
     cap type Tool { use_tool }\n\
     {G} { return f; }\n\
     fn use_it(f: Fn(i64) -> &Tool) -> i64 ! {} { let r: Fn(i64) -> &Tool = g(1, f); return 0; }\n";

/// Inner-ring module owning a cap in `g`; `mk` is NON-generic so only `g` is an
/// instance.
const INNER_OWNED_LET: &str = "module app;\n\
     cap type Tool { use_tool }\n\
     fn mk(u: i64) -> Tool ! {} { return mk(u); }\n\
     {G} ! {} { let c: Tool = mk(1); return 0; }\n\
     fn boot() -> i64 ! {} { return g(1); }\n";

#[test]
fn outer_ring_cap_rules_follow_the_definer_for_generics() {
    let with = |template: &str, sig: &str| template.replace("{G}", sig);
    let (gen_sig, twin_sig) = ("fn g<T>(x: T) -> i64", "fn g(x: i64) -> i64");
    let (gen_ref, twin_ref) = (
        "fn g<T>(x: T, f: Fn(i64) -> &Tool) -> Fn(i64) -> &Tool",
        "fn g(x: i64, f: Fn(i64) -> &Tool) -> Fn(i64) -> &Tool",
    );
    // Reject direction: an inner-ring first module does not hide the outer rules.
    assert_eq!(
        codes(
            "first.sigil",
            &format!("{INNER_FIRST}{}", with(R001_OWNED_LET, gen_sig))
        ),
        set(&["R001"]),
        "outer generic owning a cap, inner module first (main: accepted)"
    );
    assert_eq!(
        codes(
            "first.sigil",
            &format!("{INNER_FIRST}{}", with(R001_OWNED_LET, twin_sig))
        ),
        set(&["R001"]),
        "SC-P4: the non-generic twin on the same layout"
    );
    assert_eq!(
        codes(
            "first.sigil",
            &format!("{INNER_FIRST}{}", with(R002_REF_RET, gen_ref))
        ),
        set(&["R002"]),
        "outer generic returning a cap-reference type, inner module first (main: accepted)"
    );
    assert_eq!(
        codes(
            "first.sigil",
            &format!("{INNER_FIRST}{}", with(R002_REF_RET, twin_ref))
        ),
        set(&["R002"]),
        "SC-P4: the non-generic twin on the same layout"
    );
    // Same-module instantiation of an inner-ring generic: governed by its inner definer, so
    // the outer rules do not apply — exactly the non-generic twin's verdict, END TO END: the
    // instance is emitted in the inner ring (p2b/tworing refused it with R007).
    let inner_ref = R002_REF_RET.replace("#[ring(outer)]\nmodule app;", "module app;");
    for (label, generic, twin) in [
        (
            "inner generic owning a cap, outer module first (main: R001)",
            with(INNER_OWNED_LET, gen_sig),
            with(INNER_OWNED_LET, twin_sig),
        ),
        (
            "inner generic returning a cap-reference type, outer module first (main: R002)",
            with(&inner_ref, gen_ref),
            with(&inner_ref, twin_ref),
        ),
    ] {
        assert_eq!(
            codes("first.sigil", &format!("{OUTER_FIRST}{generic}")),
            BTreeSet::new(),
            "{label}"
        );
        assert_eq!(
            codes("first.sigil", &format!("{OUTER_FIRST}{twin}")),
            BTreeSet::new(),
            "{label}: the non-generic twin agrees"
        );
    }
    // An inner-ring generic reached from an OUTER module: by bare name it is not in scope
    // (T062, like its twin); made `pub` and imported, the call is cross-ring (R004, like its
    // twin). BUG-5b round 3 pinned R001/R002 here, the meet's verdict on a body resolved in
    // the outer caller's scope.
    let inner_mk_generic = "module app;\n\
         cap type Tool { use_tool }\n\
         fn mk<U>(u: U) -> Tool ! {} { return mk(u); }\n\
         fn g<T>(x: T) -> i64 { let c: Tool = mk(x); return 0; }\n";
    let outer_caller = "#[ring(outer)]\nmodule first;\n\
         fn boot() -> i64 ! {} { return g(1); }\n";
    let own_caller = "fn boot() -> i64 { return g(1); }\n";
    assert_eq!(
        codes("app.sigil", &format!("{inner_mk_generic}{outer_caller}")),
        set(&["T062"]),
        "inner generic owning a cap, OUTER caller by bare name, inner definer first"
    );
    assert_eq!(
        codes("first.sigil", &format!("{outer_caller}{inner_mk_generic}")),
        set(&["T062"]),
        "inner generic owning a cap, OUTER caller by bare name, caller first"
    );
    assert_eq!(
        codes("app.sigil", &format!("{inner_mk_generic}{own_caller}")),
        BTreeSet::new(),
        "control: the same generic instantiated from its own inner module is accepted"
    );
    assert_eq!(
        codes(
            "app.sigil",
            &format!(
                "{}{outer_caller}",
                inner_mk_generic.replace("fn g<T>(x: T)", "fn g(x: i64)")
            )
        ),
        set(&["T062"]),
        "the non-generic twin does not resolve from the outer caller either"
    );
    let pub_mk_generic = inner_mk_generic.replace("fn g<T>", "pub fn g<T>");
    let importing_caller =
        outer_caller.replace("module first;\n", "module first;\nuse sigil::app;\n");
    assert_ne!(pub_mk_generic, inner_mk_generic);
    assert_ne!(importing_caller, outer_caller);
    assert_eq!(
        codes("app.sigil", &format!("{pub_mk_generic}{importing_caller}")),
        set(&["R004"]),
        "made `pub` and imported: the outer caller's call is cross-ring (LG-1)"
    );
    assert_eq!(
        codes(
            "app.sigil",
            &format!(
                "{}{importing_caller}",
                pub_mk_generic.replace("fn g<T>(x: T)", "fn g(x: i64)")
            )
        ),
        set(&["R004"]),
        "SC-P4: the non-generic twin, `pub` and imported, is the same cross-ring call"
    );
    let inner_ref_generic = "module app;\n\
         cap type Tool { use_tool }\n\
         fn g<T>(x: T, f: Fn(i64) -> &Tool) -> Fn(i64) -> &Tool { return f; }\n";
    let outer_use_it = "#[ring(outer)]\nmodule first;\n\
         fn use_it(f: Fn(i64) -> &Tool) -> i64 ! {} { let r: Fn(i64) -> &Tool = g(1, f); return 0; }\n";
    assert_eq!(
        codes("app.sigil", &format!("{inner_ref_generic}{outer_use_it}")),
        set(&["T062"]),
        "inner generic returning a cap-reference type, OUTER caller by bare name"
    );
    assert_eq!(
        codes(
            "app.sigil",
            &format!(
                "{inner_ref_generic}{}",
                outer_use_it.replace("g(1, f)", "f")
            )
        ),
        BTreeSet::new(),
        "control: the outer `let` of the cap-reference closure type without the instance"
    );
    assert_eq!(
        codes(
            "app.sigil",
            &format!(
                "{}{outer_use_it}",
                inner_ref_generic.replace("fn g<T>(x: T, f", "fn g(x: i64, f")
            )
        ),
        set(&["T062"]),
        "the non-generic twin does not resolve from the outer caller either"
    );
}

// ── Closures lifted inside an instance follow the DEFINER ─────────────────────
//
// A lambda-lifted closure is named `{module being checked}::__closure_N` and filed by that
// prefix at the drain. An instance body is checked in its DEFINER's scope (LG-2/LG-3), so a
// closure lifted inside one carries the DEFINER's prefix and is homed under the definer
// (`instance_homes`): the closure is the definer's code wherever the generic is
// instantiated. Before BUG-5b round 2 a closure lifted inside a free-fn instance carried
// the CALLER's prefix and was checked under the caller's ring and trust alone — wrapping
// `handle Unsafe` in a closure laundered an untrusted definer's code through a trusted
// caller.

/// The `Fn`-taking helper both closure programs apply their closure through.
const APPLY_HELPER: &str = "pub fn h(f: Fn(i64) -> i64) -> i64 { return f(42); }\n";

/// An UNTRUSTED module's generic that wraps `handle Unsafe` in a closure.
const UNTRUSTED_GENERIC_CLOSURE_UNSAFE: &str = "#[ring(outer)]\nmodule defs;\n\
     pub fn h(f: Fn(i64) -> i64) -> i64 { return f(42); }\n\
     pub fn danger<T>(x: T) -> i64 ! {} { return h(fn(y: i64) -> i64 { handle Unsafe { let _x: i64 = 1; }; return 0; }); }\n";

/// REGRESSION (BUG-5b round 2): the closure is the untrusted module's code wherever the
/// generic is instantiated — exactly E002, matching the non-generic twin. Before round 2
/// (and on the pre-routing compiler): accepted, because the closure was named
/// `user::__closure_N` and checked under the TRUSTED caller alone.
#[test]
fn closure_lifted_in_an_instance_is_checked_under_definer_trust() {
    let src = format!("{UNTRUSTED_GENERIC_CLOSURE_UNSAFE}{TRUSTED_USER_OF_DEFS}");
    assert_eq!(codes("defs.sigil", &src), set(&["E002"]));
}

/// SC-P4 controls for the closure trust direction: the non-generic twin (whose
/// closure always carried the definer's prefix) and the generic instantiated from
/// its OWN untrusted module are both exactly E002 — so E002 is a live detector
/// through a closure on this layout.
#[test]
fn closure_trust_twins_prove_e002_fires_through_a_closure() {
    let nongeneric = format!(
        "#[ring(outer)]\nmodule defs;\n{APPLY_HELPER}\
         pub fn danger(x: i64) -> i64 ! {{}} {{ return h(fn(y: i64) -> i64 {{ handle Unsafe {{ let _x: i64 = 1; }}; return 0; }}); }}\n"
    );
    assert_eq!(
        codes("defs.sigil", &format!("{nongeneric}{TRUSTED_USER_OF_DEFS}")),
        set(&["E002"]),
        "NON-generic untrusted closure `handle Unsafe` called from a trusted module"
    );
    let same_module = format!(
        "{UNTRUSTED_GENERIC_CLOSURE_UNSAFE}fn boot() -> i64 ! {{}} {{ return danger(1); }}\n"
    );
    assert_eq!(
        codes("defs.sigil", &same_module),
        set(&["E002"]),
        "generic with the closure instantiated from its own untrusted module"
    );
}

/// LG-4 (closes SR-019's closure over-rejection): a TRUSTED module's generic that wraps
/// `handle Unsafe` in a closure is ACCEPTED from an UNTRUSTED caller, exactly as its
/// non-generic twin is — the closure is lifted while the body is checked in the trusted
/// definer's scope. BUG-5b round 3 rejected it with E002 (the closure was lifted in the
/// untrusted caller's scope and the meet was untrusted); the twin was accepted, and the two
/// verdicts differed by design of the meet. The follow-up SR-019 named reunites them.
#[test]
fn trusted_generic_closure_is_accepted_from_an_untrusted_caller() {
    let trusted_defs = format!(
        "#[ring(outer)] #[trusted]\nmodule defs;\n{APPLY_HELPER}\
         pub fn danger<T>(x: T) -> i64 ! {{}} {{ return h(fn(y: i64) -> i64 {{ handle Unsafe {{ let _x: i64 = 1; }}; return 0; }}); }}\n"
    );
    let untrusted_user = "#[ring(outer)]\nmodule user;\n\
         use sigil::defs;\n\
         fn boot() -> i64 ! {} { return danger(1); }\n";
    assert_eq!(
        codes("defs.sigil", &format!("{trusted_defs}{untrusted_user}")),
        BTreeSet::new(),
        "trusted definer, untrusted caller: the closure is the definer's code"
    );
    assert_eq!(
        codes("user.sigil", &format!("{untrusted_user}{trusted_defs}")),
        BTreeSet::new(),
        "untrusted caller first"
    );
    let nongeneric = format!(
        "#[ring(outer)] #[trusted]\nmodule defs;\n{APPLY_HELPER}\
         pub fn danger(x: i64) -> i64 ! {{}} {{ return h(fn(y: i64) -> i64 {{ handle Unsafe {{ let _x: i64 = 1; }}; return 0; }}); }}\n"
    );
    assert_eq!(
        codes("defs.sigil", &format!("{nongeneric}{untrusted_user}")),
        BTreeSet::new(),
        "SC-P4: the non-generic twin is accepted"
    );
}

// ── The round-2 review repros: trust is never borrowed from a TRUSTED caller ───
//
// Each program below was ACCEPTED by main `ae026aec` and is exactly E002: an untrusted
// module's `handle Unsafe` (bare, in a nested closure, or in a closure lifted AFTER a nested
// instance's re-check) ran with the authority of a trusted module that either sorted first
// (main filed the instance under it) or was the caller whose name prefix the lifted closure
// carried. The non-generic twins are the SC-P4 controls: E002 fires on the same layouts
// without generics. (The fourth repro, `shadow`, lives in
// `caller_scope_helper_never_reaches_a_generic_body`: nothing is shadowed any more.)

/// An UNTRUSTED module's generic whose `handle Unsafe` sits two closures deep.
const UNTRUSTED_GENERIC_NESTED_CLOSURE: &str = "#[ring(outer)]\nmodule defs;\n\
     pub fn h(f: Fn(i64) -> i64) -> i64 { return f(42); }\n\
     pub fn danger<T>(x: T) -> i64 ! {} { return h(fn(y: i64) -> i64 { return h(fn(z: i64) -> i64 { handle Unsafe { let _x: i64 = 1; }; return 0; }); }); }\n";

/// A TRUSTED module whose pure generic `tg` is instantiated INSIDE the untrusted
/// generic below, immediately before that generic lifts its closure.
const TRUSTED_TG: &str = "#[ring(outer)] #[trusted]\nmodule tr;\n\
     pub fn tg<T>(x: T) -> i64 ! {} { return 0; }\n";

/// An UNTRUSTED generic that instantiates `tr::tg` (imported: a generic body reaches another
/// module's generic through its DEFINER's `use`, LG-1/LG-2), THEN lifts a closure holding
/// `handle Unsafe`: the closure must get `danger`'s definer back, not `tg`'s.
const UNTRUSTED_GENERIC_AFTER_NESTED_INSTANCE: &str = "#[ring(outer)]\nmodule defs;\n\
     use sigil::tr;\n\
     pub fn h(f: Fn(i64) -> i64) -> i64 { return f(42); }\n\
     pub fn danger<T>(x: T) -> i64 ! {} { let a: i64 = tg(x); return h(fn(y: i64) -> i64 { handle Unsafe { let _x: i64 = 1; }; return 0; }); }\n";

#[test]
fn review_repros_borrowing_a_trusted_modules_authority_are_e002() {
    assert_eq!(
        codes(
            "user.sigil",
            &format!("{TRUSTED_USER_OF_DEFS}{UNTRUSTED_GENERIC_HANDLE_UNSAFE}")
        ),
        set(&["E002"]),
        "review repro `e002-userfirst`: trusted caller first (main: accepted)"
    );
    assert_eq!(
        codes(
            "defs.sigil",
            &format!("{UNTRUSTED_GENERIC_NESTED_CLOSURE}{TRUSTED_USER_OF_DEFS}")
        ),
        set(&["E002"]),
        "review repro `nested-closure` (main: accepted)"
    );
    assert_eq!(
        codes(
            "tr.sigil",
            &format!("{TRUSTED_TG}{UNTRUSTED_GENERIC_AFTER_NESTED_INSTANCE}{TRUSTED_USER_OF_DEFS}")
        ),
        set(&["E002"]),
        "review repro `nested-instance-restore` (main: accepted)"
    );
    // SC-P4: the non-generic twins are E002 on the same layouts.
    let degeneric = |src: &str| src.replace("danger<T>(x: T)", "danger(x: i64)");
    assert_eq!(
        codes(
            "user.sigil",
            &format!(
                "{TRUSTED_USER_OF_DEFS}{}",
                degeneric(UNTRUSTED_GENERIC_HANDLE_UNSAFE)
            )
        ),
        set(&["E002"]),
        "control: `e002-userfirst` without generics"
    );
    assert_eq!(
        codes(
            "defs.sigil",
            &format!(
                "{}{TRUSTED_USER_OF_DEFS}",
                degeneric(UNTRUSTED_GENERIC_NESTED_CLOSURE)
            )
        ),
        set(&["E002"]),
        "control: `nested-closure` without generics"
    );
    assert_eq!(
        codes(
            "tr.sigil",
            &format!(
                "{TRUSTED_TG}{}{TRUSTED_USER_OF_DEFS}",
                degeneric(UNTRUSTED_GENERIC_AFTER_NESTED_INSTANCE)
            )
        ),
        set(&["E002"]),
        "control: `nested-instance-restore` without generics"
    );
    // LG-1 inside a generic body: `tg` resolves through the DEFINER's `use`; without it the
    // body does not resolve the name, whoever instantiates the generic.
    let without_import = UNTRUSTED_GENERIC_AFTER_NESTED_INSTANCE.replace("use sigil::tr;\n", "");
    assert_ne!(
        without_import, UNTRUSTED_GENERIC_AFTER_NESTED_INSTANCE,
        "the rewrite must remove the import"
    );
    assert_eq!(
        codes(
            "tr.sigil",
            &format!("{TRUSTED_TG}{without_import}{TRUSTED_USER_OF_DEFS}")
        ),
        set(&["T062"]),
        "a generic body resolves another module's generic only through its own `use` (LG-2)"
    );
}

// ── Scope of the accept direction: the ring-blind second E001 emitter ─────────
//
// `governing_context` is consulted by `check_effects` and `check_rings` only. The
// other E001 emitter, `bind_and_check_effect_rows` (`type_check/expressions/calls.rs`),
// runs in the TYPE-CHECK pass at a generic call site and reads no module at all —
// no ring, no trust — so the definer's ring can neither enable nor suppress it. The
// inner-ring exemption pinned above is therefore an exemption from `check_effects`
// ONLY: a generic call inside such a generic that passes an effectful closure to a
// concrete empty-row formal still rejects, exactly as its non-generic twin does.

/// An INNER-ring definer whose generic `g<T>` passes a `Log`-performing closure to
/// a generic callee's concrete `! { }` formal. `{BODY}` is the closure body.
const INNER_DEFINER_GENERIC_ROW_ARG: &str = "module app;\n\
     effect Log;\n\
     fn logit() -> i64 ! { Log } { return 0; }\n\
     fn take<T>(f: Fn(i64) -> i64 ! { }, x: T) -> i64 { return f(1); }\n\
     fn g<T>(x: T) -> i64 { return take(fn(y: i64) -> i64 { {BODY} }, x); }\n\
     fn boot() -> i64 { return g(1); }\n";

/// The inner-ring exemption does not reach the ring-blind row check: with an outer
/// module first, the inner-ring definer's generic is exactly {E001}, as is its
/// non-generic twin; the pure-closure control on the same layout is accepted END TO END
/// (p2b/tworing refused it at emission with R007: its instances were filed under the outer
/// first module; they are emitted in the inner ring now, LG-5).
#[test]
fn inner_ring_definer_accept_does_not_reach_the_ring_blind_row_check() {
    let effectful = INNER_DEFINER_GENERIC_ROW_ARG.replace("{BODY}", "return logit();");
    assert_eq!(
        codes("first.sigil", &format!("{OUTER_FIRST}{effectful}")),
        set(&["E001"]),
        "inner-ring definer, generic: the call-site row check fires regardless of routing"
    );
    let twin = effectful.replace("fn g<T>(x: T)", "fn g(x: i64)");
    assert_eq!(
        codes("first.sigil", &format!("{OUTER_FIRST}{twin}")),
        set(&["E001"]),
        "the non-generic twin agrees"
    );
    let pure = INNER_DEFINER_GENERIC_ROW_ARG.replace("{BODY}", "return y;");
    assert_eq!(
        codes("first.sigil", &format!("{OUTER_FIRST}{pure}")),
        BTreeSet::new(),
        "control: a pure closure on the same layout compiles end to end"
    );
}

// ── LG-1: a generic free fn resolves like a non-generic one ────────────────────
//
// A generic free fn used to be looked up by BARE NAME in a program-wide table, before and
// independently of `use` scope and the R004 cross-ring rule, so an inner-ring module could
// call an outer-ring module's pure generic directly — no `use`, no `grant` — where the
// non-generic twin was exactly T062 without `use` and exactly R004 with it (KNOWN_GAPS
// "Generic functions resolve by bare name across modules", first vector; the pin
// `known_gap_generic_free_fn_call_bypasses_use_and_r004` measured it as it stood). The
// generic now takes the twin's verdict in every layout, and a same-ring imported generic
// compiles.

const OUTER_PURE_GENERIC: &str = "#[ring(outer)]\nmodule defs;\n\
     pub fn og<T>(x: T) -> i64 ! {} { return 7; }\n";

const INNER_CALLER_OF_OG: &str = "module app;\n\
     fn boot() -> i64 { return og(1); }\n";

#[test]
fn generic_free_fn_call_obeys_use_and_r004() {
    let nongeneric = OUTER_PURE_GENERIC.replace("og<T>(x: T)", "og(x: i64)");
    assert_ne!(
        nongeneric, OUTER_PURE_GENERIC,
        "the rewrite must reach the generic"
    );
    for (label, defs) in [
        ("generic", OUTER_PURE_GENERIC),
        ("non-generic twin", &nongeneric),
    ] {
        assert_eq!(
            codes("defs.sigil", &format!("{defs}{INNER_CALLER_OF_OG}")),
            set(&["T062"]),
            "{label}: an inner module's bare call without `use` does not resolve (definer first)"
        );
        assert_eq!(
            codes("app.sigil", &format!("{INNER_CALLER_OF_OG}{defs}")),
            set(&["T062"]),
            "{label}: the same with the caller first"
        );
        let with_use =
            INNER_CALLER_OF_OG.replace("module app;\n", "module app;\nuse sigil::defs;\n");
        assert_eq!(
            codes("defs.sigil", &format!("{defs}{with_use}")),
            set(&["R004"]),
            "{label}: with `use`, an inner module's call into the outer ring is a cross-ring call"
        );
        assert_eq!(
            codes("app.sigil", &format!("{with_use}{defs}")),
            set(&["R004"]),
            "{label}: the same with the caller first"
        );
        let same_ring_caller = "#[ring(outer)]\nmodule app;\n\
             use sigil::defs;\n\
             fn boot() -> i64 { return og(1); }\n";
        assert_eq!(
            codes("defs.sigil", &format!("{defs}{same_ring_caller}")),
            BTreeSet::new(),
            "{label}: a same-ring caller that imports the module compiles (definer first)"
        );
        assert_eq!(
            codes("app.sigil", &format!("{same_ring_caller}{defs}")),
            BTreeSet::new(),
            "{label}: the same with the caller first — no R007 (LG-5)"
        );
    }
}

// ── LG-2: a generic body resolves in its DEFINER's scope ──────────────────────
//
// The companion of LG-1, in the other direction. A generic free fn's body used to be
// re-checked in the scope of the module whose call created the instance — its function
// sigs (PRIVATE ones included), `use` scope and ring (SR-019) — so a generic defined in
// `lib` could call a private function of any module that instantiated it, by bare name,
// where the non-generic twin is exactly T062 (bare) or exactly T155 (qualified)
// (KNOWN_GAPS second vector; `known_gap_generic_body_reaches_the_instantiating_modules_private_fns`
// pinned it as it stood). The body now resolves in `lib`'s scope: both spellings get the
// twin's verdict, in both module orders.

/// A trusted outer-ring module with a private FFI wrapper and a private pure function, which
/// imports `lib` and instantiates its generics with both private functions in scope.
const HOST_WITH_PRIVATES: &str = "#[ring(outer)] #[trusted]\nmodule host;\n\
     use sigil::lib;\n\
     extern \"C\" fn fs_read(path: i32, path_len: i32) -> i64 ! { FFI, Unsafe };\n\
     fn raw(p: i32, n: i32) -> i64 ! { FFI, Unsafe } { let r: i64 @Internal = fs_read(p, n); return 0; }\n\
     fn secret_helper(y: i64) -> i64 { return y * 2; }\n\
     pub fn boot(p: i32, n: i32) -> i64 ! { FFI, Unsafe } { return g(1, p, n); }\n\
     pub fn boot2(y: i64) -> i64 { return h(1, y); }\n";

/// An untrusted outer-ring module whose generics name `host`'s private functions.
const GENERICS_NAMING_HOST_PRIVATES: &str = "#[ring(outer)]\nmodule lib;\n\
     pub fn g<T>(x: T, p: i32, n: i32) -> i64 ! { FFI, Unsafe } { return raw(p, n); }\n\
     pub fn h<T>(x: T, y: i64) -> i64 { return secret_helper(y); }\n";

#[test]
fn generic_body_resolves_in_its_definers_scope() {
    for (file, src) in [
        (
            "host.sigil",
            format!("{HOST_WITH_PRIVATES}{GENERICS_NAMING_HOST_PRIVATES}"),
        ),
        (
            "lib.sigil",
            format!("{GENERICS_NAMING_HOST_PRIVATES}{HOST_WITH_PRIVATES}"),
        ),
    ] {
        assert_eq!(
            codes(file, &src),
            set(&["T062"]),
            "{file}: `raw` and `secret_helper` do not resolve in `lib`'s scope"
        );
    }
    let qualified = GENERICS_NAMING_HOST_PRIVATES
        .replace("return raw(p, n);", "return host::raw(p, n);")
        .replace("return secret_helper(y);", "return host::secret_helper(y);");
    assert_ne!(
        qualified, GENERICS_NAMING_HOST_PRIVATES,
        "the rewrite must reach the calls"
    );
    for (file, src) in [
        ("host.sigil", format!("{HOST_WITH_PRIVATES}{qualified}")),
        ("lib.sigil", format!("{qualified}{HOST_WITH_PRIVATES}")),
    ] {
        assert_eq!(
            codes(file, &src),
            set(&["T155"]),
            "{file}: qualified, the private functions are refused by the privacy rule"
        );
    }

    // SC-P4: the non-generic twins. `host` drops its calls (a `use` in both directions is a
    // cyclic module dependency, refused) and `lib` gains `use sigil::host`, so only the
    // resolution verdict remains.
    let host_without_calls = HOST_WITH_PRIVATES
        .replace("use sigil::lib;\n", "")
        .replace(
            "pub fn boot(p: i32, n: i32) -> i64 ! { FFI, Unsafe } { return g(1, p, n); }\n",
            "",
        )
        .replace("pub fn boot2(y: i64) -> i64 { return h(1, y); }\n", "");
    assert_ne!(
        host_without_calls, HOST_WITH_PRIVATES,
        "the rewrite must reach the calls"
    );
    let twin = GENERICS_NAMING_HOST_PRIVATES
        .replace("g<T>(x: T, p: i32, n: i32)", "g(x: i64, p: i32, n: i32)")
        .replace("h<T>(x: T, y: i64)", "h(x: i64, y: i64)")
        .replace("module lib;\n", "module lib;\nuse sigil::host;\n");
    assert_ne!(
        twin, GENERICS_NAMING_HOST_PRIVATES,
        "the rewrite must reach the generics"
    );
    assert_eq!(
        codes("host.sigil", &format!("{host_without_calls}{twin}")),
        set(&["T062"]),
        "control: the non-generic twin's bare calls do not resolve a private function"
    );
    let qualified_twin = twin
        .replace("return raw(p, n);", "return host::raw(p, n);")
        .replace("return secret_helper(y);", "return host::secret_helper(y);");
    assert_ne!(qualified_twin, twin, "the rewrite must reach the calls");
    assert_eq!(
        codes(
            "host.sigil",
            &format!("{host_without_calls}{qualified_twin}")
        ),
        set(&["T155"]),
        "control: the qualified twin is refused by the privacy rule"
    );

    // A generic impl method takes its definer's scope too (LG-3): no leak, as before.
    let method_lib = "#[ring(outer)]\nmodule lib;\n\
         record Box<T> { v: T }\n\
         impl Box<T> {\n\
             pub fn go(self: Box<T>, p: i32, n: i32) -> i64 ! { FFI, Unsafe } { return raw(p, n); }\n\
             pub fn go2(self: Box<T>, y: i64) -> i64 { return secret_helper(y); }\n\
         }\n";
    let host_calling_methods = HOST_WITH_PRIVATES
        .replace(
            "return g(1, p, n);",
            "let b: Box<i64> = Box { v: 1 }; return b.go(p, n);",
        )
        .replace(
            "return h(1, y);",
            "let b: Box<i64> = Box { v: 1 }; return b.go2(y);",
        );
    assert_ne!(
        host_calling_methods, HOST_WITH_PRIVATES,
        "the rewrite must reach the calls"
    );
    assert_eq!(
        codes("host.sigil", &format!("{host_calling_methods}{method_lib}")),
        set(&["T062"]),
        "control: a generic impl method does not reach the instantiator's private functions"
    );

    // Across rings: an inner-ring generic cannot reach an outer module's private function,
    // and the outer module cannot reach the inner generic — by bare name T062, with `use` a
    // cross-ring call (R004), in both orders. Before LG-1 the outer-first layout compiled
    // and the inner-first layout was R007 (filing, not a fence).
    let host_pure = "#[ring(outer)] #[trusted]\nmodule host;\n\
         fn secret_helper(y: i64) -> i64 { return y * 2; }\n\
         pub fn boot2(y: i64) -> i64 { return h(1, y); }\n";
    let inner_pure = "module lib;\n\
         pub fn h<T>(x: T, y: i64) -> i64 { return secret_helper(y); }\n";
    assert_eq!(
        codes("host.sigil", &format!("{host_pure}{inner_pure}")),
        set(&["T062"]),
        "across rings, bare: the inner generic is not in the outer module's scope"
    );
    assert_eq!(
        codes("lib.sigil", &format!("{inner_pure}{host_pure}")),
        set(&["T062"]),
        "across rings, bare, inner definer first"
    );
    let host_importing = host_pure.replace("module host;\n", "module host;\nuse sigil::lib;\n");
    assert_ne!(host_importing, host_pure, "the rewrite must add the import");
    assert_eq!(
        codes("host.sigil", &format!("{host_importing}{inner_pure}")),
        set(&["R004"]),
        "across rings, with `use`: a cross-ring call"
    );
    assert_eq!(
        codes("lib.sigil", &format!("{inner_pure}{host_importing}")),
        set(&["R004"]),
        "across rings, with `use`, inner definer first"
    );
}

// ── R004 inside a generic body follows the DEFINER ────────────────────────────
//
// The call resolver (`call_resolve.rs`) decides R004 against `tracker.current_module_ring`,
// which an instance body swaps for its DEFINER's ring (LG-2). So a call inside a generic
// body is judged against the ring of the module that defines the generic, exactly as the
// same call in the non-generic twin is — never against the instantiating module's ring, as
// it was while the body was re-checked in the caller's scope (SR-019). The call INTO the
// generic is judged at its own call site (LG-1).

/// The inner-ring module every generic below calls.
const R004_CORE: &str = "module core_lib;\npub fn twice(x: i64) -> i64 { return x * 2; }\n";
/// An inner-ring generic calling inner-ring `core_lib`: a same-ring call for its definer.
const R004_INNER_DEFINER: &str = "module lib;\nuse core_lib;\n\
     pub fn g<T>(x: T) -> i64 { return core_lib::twice(21); }\n";
/// An outer-ring generic calling inner-ring `core_lib`: a cross-ring call for its definer.
const R004_OUTER_DEFINER: &str = "#[ring(outer)]\nmodule defs;\nuse core_lib;\n\
     pub fn og<T>(x: T) -> i64 { return core_lib::twice(21); }\n";

#[test]
fn r004_in_a_generic_body_follows_the_definer() {
    // Inner-ring definer. Its body's call is same-ring for the definer, so the body is clean
    // wherever it is instantiated; an OUTER instantiator's call INTO the generic is the
    // cross-ring call, reported at that call site (LG-1), and an inner instantiator compiles.
    let outer_tool =
        "#[ring(outer)]\nmodule tool;\nuse sigil::lib;\npub fn run() -> i64 { return g(1); }\n";
    assert_eq!(
        codes(
            "core_lib.sigil",
            &format!("{R004_CORE}{R004_INNER_DEFINER}{outer_tool}")
        ),
        set(&["R004"]),
        "an outer-ring instantiator's call into an inner generic crosses the ring boundary"
    );
    let inner_tool = outer_tool.replace("#[ring(outer)]\n", "");
    assert_eq!(
        codes(
            "core_lib.sigil",
            &format!("{R004_CORE}{R004_INNER_DEFINER}{inner_tool}")
        ),
        BTreeSet::new(),
        "control: an inner-ring instantiator keeps everything in one ring"
    );
    // Through another generic: `h` is reached from inner-ring `g`'s body through `lib`'s own
    // `use` (LG-2), and both bodies are same-ring for their definers.
    let chain = "module lib2;\nuse core_lib;\n\
                 pub fn h<T>(x: T) -> i64 { return core_lib::twice(21); }\n\
                 module lib;\nuse sigil::lib2;\npub fn g<T>(x: T) -> i64 { return h(x); }\n";
    assert_eq!(
        codes("core_lib.sigil", &format!("{R004_CORE}{chain}{outer_tool}")),
        set(&["R004"]),
        "through another generic: the outer instantiator's call is still the cross-ring call"
    );
    assert_eq!(
        codes("core_lib.sigil", &format!("{R004_CORE}{chain}{inner_tool}")),
        BTreeSet::new(),
        "control: the same chain reached from an inner-ring module"
    );

    // Outer-ring definer. Its body's call into inner-ring `core_lib` is cross-ring FOR THE
    // DEFINER, so it is R004 wherever the generic is instantiated — from an inner module
    // (whose call into the outer generic is a cross-ring call of its own, LG-1) and from an
    // outer module (whose call is same-ring, so the body is built and judged in `defs`'
    // ring). While the body was judged in the instantiator's ring, an inner instantiator
    // made the definer's cross-ring call "stay in one ring" and the program compiled.
    let inner_app = "module app;\nuse sigil::defs;\npub fn boot() -> i64 { return og(1); }\n";
    assert_eq!(
        codes(
            "app.sigil",
            &format!("{inner_app}{R004_CORE}{R004_OUTER_DEFINER}")
        ),
        set(&["R004"]),
        "inner instantiator of an outer generic, instantiator first"
    );
    assert_eq!(
        codes(
            "defs.sigil",
            &format!("{R004_OUTER_DEFINER}{R004_CORE}{inner_app}")
        ),
        set(&["R004"]),
        "inner instantiator of an outer generic, definer first (p2b/tworing: R007)"
    );
    let outer_app =
        "#[ring(outer)]\nmodule tool;\nuse sigil::defs;\npub fn run() -> i64 { return og(1); }\n";
    assert_eq!(
        codes(
            "core_lib.sigil",
            &format!("{R004_CORE}{R004_OUTER_DEFINER}{outer_app}")
        ),
        set(&["R004"]),
        "outer instantiator: the definer's own cross-ring call is judged in the definer's ring"
    );
    let nongeneric = R004_OUTER_DEFINER.replace("og<T>(x: T)", "og(x: i64)");
    assert_ne!(
        nongeneric, R004_OUTER_DEFINER,
        "the rewrite must reach the generic"
    );
    assert_eq!(
        codes("core_lib.sigil", &format!("{R004_CORE}{nongeneric}")),
        set(&["R004"]),
        "SC-P4: the non-generic twin's body is judged against its own module's ring"
    );

    // A generic method is never split across rings: a method call resolves only among modules
    // in the caller's ring, so another ring's generic method is exactly T132 from either side,
    // while the same call within one ring compiles.
    let method_lib = "{RING}module lib;\nrecord Box<T> { v: T }\n\
                      impl Box<T> {\n\
                      pub fn go(self: Box<T>) -> i64 { return 1; }\n\
                      }\n";
    let method_user = "{RING}module tool;\nuse lib;\n\
                       pub fn run() -> i64 { let b: Box<i64> = Box { v: 1 }; return b.go(); }\n";
    let outer = "#[ring(outer)]\n";
    for (lib_ring, user_ring, expected) in [
        ("", outer, set(&["T132"])),
        (outer, "", set(&["T132"])),
        ("", "", BTreeSet::new()),
        (outer, outer, BTreeSet::new()),
    ] {
        let src = format!(
            "{}{}",
            method_lib.replace("{RING}", lib_ring),
            method_user.replace("{RING}", user_ring)
        );
        assert_eq!(
            codes("lib.sigil", &src),
            expected,
            "method defined under {lib_ring:?}, called from {user_ring:?}"
        );
    }
}

// ── R008's call half: an `extern` call inside generic code is the DEFINER's ────

/// An untrusted outer-ring generic naming `fs_read`, which `lib` does not declare.
const UNTRUSTED_GENERIC_NAMES_FS_READ: &str = "#[ring(outer)]\nmodule lib;\n\
     pub fn g<T>(x: T, p: i32, n: i32) -> i64 ! { FFI, Unsafe } { let r: i64 @Internal = fs_read(p, n); return 0; }\n";

/// A trusted module that declares `fs_read`, imports `lib` and instantiates its generic.
const TRUSTED_DECLARER_OF_FS_READ: &str = "#[ring(outer)] #[trusted]\nmodule host;\n\
     use sigil::lib;\n\
     extern \"C\" fn fs_read(path: i32, path_len: i32) -> i64 ! { FFI, Unsafe };\n\
     pub fn boot(p: i32, n: i32) -> i64 ! { FFI, Unsafe } { return g(1, p, n); }\n";

/// LG-2: the instance's `fs_read` resolves in `lib`'s scope, where there is no such extern,
/// so the program is exactly T062 in both module orders, whatever `lib`'s trust — as the
/// non-generic twin is. Before LG-2 the name resolved to the trusted instantiator's extern,
/// the untrusted generic emitted the host import, and R008's call half was the fence (exactly
/// R008); the fence is now a backstop, see `r008_call_half_holds_an_untrusted_definers_own_extern`.
#[test]
fn generic_body_cannot_reach_an_instantiators_extern() {
    let trusted_lib = UNTRUSTED_GENERIC_NAMES_FS_READ.replace(
        "#[ring(outer)]\nmodule lib;",
        "#[ring(outer)] #[trusted]\nmodule lib;",
    );
    let twin = UNTRUSTED_GENERIC_NAMES_FS_READ
        .replace("g<T>(x: T, p: i32, n: i32)", "g(x: i64, p: i32, n: i32)");
    assert_ne!(
        twin, UNTRUSTED_GENERIC_NAMES_FS_READ,
        "the rewrite must reach the generic"
    );
    for (label, lib) in [
        ("untrusted generic", UNTRUSTED_GENERIC_NAMES_FS_READ),
        ("trusted generic", &trusted_lib),
        ("non-generic twin", &twin),
    ] {
        for (file, src) in [
            ("host.sigil", format!("{TRUSTED_DECLARER_OF_FS_READ}{lib}")),
            ("lib.sigil", format!("{lib}{TRUSTED_DECLARER_OF_FS_READ}")),
        ] {
            assert_eq!(
                codes(file, &src),
                set(&["T062"]),
                "{label}, {file}: `fs_read` is not in `lib`'s scope"
            );
        }
    }
}

/// LG-2, the qualified spelling: `host::fs_read(p, n)` inside `lib`'s generic names a private
/// item of another module — exactly T155 in both module orders, whatever `lib`'s trust, as the
/// non-generic twin is. Before LG-2 the spelling got the bare spelling's verdicts (R008 while
/// `lib` was untrusted, a clean compile once every governing module was trusted).
#[test]
fn generic_qualified_extern_call_is_refused_by_privacy() {
    let qualified =
        UNTRUSTED_GENERIC_NAMES_FS_READ.replace("= fs_read(p, n)", "= host::fs_read(p, n)");
    assert_ne!(
        qualified, UNTRUSTED_GENERIC_NAMES_FS_READ,
        "the rewrite must reach the call"
    );
    let trusted_lib = qualified.replace(
        "#[ring(outer)]\nmodule lib;",
        "#[ring(outer)] #[trusted]\nmodule lib;",
    );
    let twin = qualified.replace("g<T>(x: T, p: i32, n: i32)", "g(x: i64, p: i32, n: i32)");
    assert_ne!(twin, qualified, "the rewrite must reach the generic");
    for (label, lib) in [
        ("untrusted generic", &qualified),
        ("trusted generic", &trusted_lib),
        ("non-generic twin", &twin),
    ] {
        for (file, src) in [
            ("host.sigil", format!("{TRUSTED_DECLARER_OF_FS_READ}{lib}")),
            ("lib.sigil", format!("{lib}{TRUSTED_DECLARER_OF_FS_READ}")),
        ] {
            assert_eq!(
                codes(file, &src),
                set(&["T155"]),
                "{label}, {file}: another module's extern is private"
            );
        }
    }
}

/// A trusted module whose generic impl method wraps the module's own `extern`.
const TRUSTED_GENERIC_WRAPPER: &str = "#[ring(outer)] #[trusted]\nmodule host;\n\
     extern \"C\" fn fs_read(path: i32, path_len: i32) -> i64 ! { FFI, Unsafe };\n\
     record Reader<T> { tag: T }\n\
     impl Reader<T> {\n\
         pub fn read(self: Reader<T>, p: i32, n: i32) -> i64 ! { FFI, Unsafe } { let r: i64 @Internal = fs_read(p, n); return 0; }\n\
     }\n";

/// The same module calling its own wrapper, so that its call can create the instance.
const TRUSTED_SELF_USE: &str = "pub fn own(p: i32, n: i32) -> i64 ! { FFI, Unsafe } { let b: Reader<i64> = Reader { tag: 2 }; return b.read(p, n); }\n";

/// An untrusted outer-ring module calling the wrapper.
const UNTRUSTED_WRAPPER_CALLER: &str = "#[ring(outer)]\nmodule tool;\n\
     use sigil::host;\n\
     pub fn run(p: i32, n: i32) -> i64 ! { FFI, Unsafe } { let b: Reader<i64> = Reader { tag: 1 }; return b.read(p, n); }\n";

/// LG-4 (closes SR-019's last over-rejection): the trusted wrapper's call reaches `host`'s
/// own extern under `host`'s own trust, so it is accepted whichever module's call creates
/// the instance — as the non-generic wrapper always was (R008's hint names it as the way to
/// give an untrusted module host access). The meet counted the instantiating module and
/// rejected the program with R008 when `tool`'s call came first.
#[test]
fn trusted_generic_wrapper_is_accepted_from_an_untrusted_module() {
    for (file, src) in [
        (
            "host.sigil",
            format!("{TRUSTED_GENERIC_WRAPPER}{UNTRUSTED_WRAPPER_CALLER}"),
        ),
        (
            "tool.sigil",
            format!("{UNTRUSTED_WRAPPER_CALLER}{TRUSTED_GENERIC_WRAPPER}"),
        ),
        (
            "tool.sigil",
            format!("{UNTRUSTED_WRAPPER_CALLER}{TRUSTED_GENERIC_WRAPPER}{TRUSTED_SELF_USE}"),
        ),
        (
            "host.sigil",
            format!("{TRUSTED_GENERIC_WRAPPER}{TRUSTED_SELF_USE}{UNTRUSTED_WRAPPER_CALLER}"),
        ),
    ] {
        assert_eq!(
            codes(file, &src),
            BTreeSet::new(),
            "{file}: the wrapper is the trusted definer's code whoever instantiates it"
        );
    }
    let nongeneric = "#[ring(outer)] #[trusted]\nmodule host;\n\
         extern \"C\" fn fs_read(path: i32, path_len: i32) -> i64 ! { FFI, Unsafe };\n\
         pub fn read(p: i32, n: i32) -> i64 ! { FFI, Unsafe } { let r: i64 @Internal = fs_read(p, n); return 0; }\n";
    let caller = "#[ring(outer)]\nmodule tool;\n\
         use sigil::host;\n\
         pub fn run(p: i32, n: i32) -> i64 ! { FFI, Unsafe } { return read(p, n); }\n";
    assert_eq!(
        codes("host.sigil", &format!("{nongeneric}{caller}")),
        BTreeSet::new(),
        "control: the non-generic wrapper is accepted from the untrusted module"
    );
}

/// R008's call half is live, and held to the DEFINER alone: an untrusted outer module that
/// declares an `extern` and calls it from its own generic is exactly {R008} — the declaration
/// half and the call half agree — from its own module and from a trusted module that
/// instantiates the generic (the trusted caller lends nothing, LG-4). SC-P4: the non-generic
/// twin is exactly {R008} on the same layouts (the declaration half alone).
#[test]
fn r008_call_half_holds_an_untrusted_definers_own_extern() {
    let untrusted_lib = "#[ring(outer)]\nmodule lib;\n\
         extern \"C\" fn fs_read(path: i32, path_len: i32) -> i64 ! { FFI, Unsafe };\n\
         pub fn g<T>(x: T, p: i32, n: i32) -> i64 ! { FFI, Unsafe } { let r: i64 @Internal = fs_read(p, n); return 0; }\n";
    let own_call = "pub fn boot(p: i32, n: i32) -> i64 ! { FFI, Unsafe } { return g(1, p, n); }\n";
    let trusted_caller = "#[ring(outer)] #[trusted]\nmodule host;\n\
         use sigil::lib;\n\
         pub fn boot(p: i32, n: i32) -> i64 ! { FFI, Unsafe } { return g(1, p, n); }\n";
    let twin = untrusted_lib.replace("g<T>(x: T, p: i32, n: i32)", "g(x: i64, p: i32, n: i32)");
    assert_ne!(twin, untrusted_lib, "the rewrite must reach the generic");
    for (label, lib) in [
        ("generic", untrusted_lib),
        ("non-generic twin", twin.as_str()),
    ] {
        assert_eq!(
            codes("lib.sigil", &format!("{lib}{own_call}")),
            set(&["R008"]),
            "{label}: an untrusted module binding and calling its own extern"
        );
        assert_eq!(
            codes("lib.sigil", &format!("{lib}{trusted_caller}")),
            set(&["R008"]),
            "{label}: a trusted instantiator lends no trust to the untrusted definer"
        );
        assert_eq!(
            codes("host.sigil", &format!("{trusted_caller}{lib}")),
            set(&["R008"]),
            "{label}: the same with the trusted module first"
        );
    }
}
