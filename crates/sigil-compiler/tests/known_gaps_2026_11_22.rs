//! Known gaps registered by the audit of 2026-11-22 (measured on `ebee71b3`): the verdict half.
//!
//! WHY THIS FILE EXISTS. Each test pins one program the compiler ACCEPTS although a rule it
//! states says the program must be refused, beside the nearest spelling of the same violation
//! that IS refused. The refused twin proves the rule is enforced and the source is well formed;
//! the accepted one is the gap. Every entry is registered OPEN in `tests/attack/KNOWN_GAPS.md`
//! under the title its test quotes.
//!
//! HOW TO READ A FAILURE. Each test is written to FAIL on the day its gap closes: the accepted
//! program then carries its twin's code. The closing change moves the entry to CLOSED and turns
//! the assertion into the regression test, in the same commit. A test that fails for any other
//! reason says the gap MOVED, which is review content too.
//!
//! WHAT IS COMPARED. Exact diagnostic code sets (STYLE section 4.7), through the same two entry
//! points `sigil check` uses: `compile_tool` for a `module tool;` program and `compile_module`
//! for everything else. The executed half (wrong values, not wrong verdicts) is
//! `crates/sigil-runtime/tests/known_gaps_2026_11_22.rs`.
//!
//! TWO EXCEPTIONS. `a_capability_deadline_under_a_reserved_instance_key_is_refused` is a
//! regression test: remediation car C7 (#887) closed its gap by refusal before this file landed.
//! It stays beside its typestate twin, which is still open, because the two share one entry.
//! `a_function_named_like_a_mangled_method_is_refused_at_its_declaration` is one too: remediation
//! car C8 closed its gap by refusal (N002) after this file landed.
//!
//! Failure direction of the file as a whole: none of the known-gap tests guards a behaviour
//! anyone should rely on. Deleting one hides an open gap; it never weakens an enforced rule. The
//! two regression tests do guard a rule: deleting one lets its gap reopen unseen.

use std::collections::BTreeSet;

use sigil_test_utils::pipeline::{compile_module_codes, compile_tool_codes};

/// A `module tool;` program's code set, checked as `sigil check` checks a tool.
fn tool(source: &str) -> BTreeSet<String> {
    compile_tool_codes(source).into_iter().collect()
}

/// Any other program's code set.
fn module(source: &str) -> BTreeSet<String> {
    compile_module_codes(source).into_iter().collect()
}

fn set(codes: &[&str]) -> BTreeSet<String> {
    codes.iter().map(|code| (*code).to_owned()).collect()
}

/// The accepted program of a known gap: an empty code set, with the ledger entry in the message.
fn assert_known_gap(codes: BTreeSet<String>, entry: &str) {
    assert_eq!(
        codes,
        set(&[]),
        "known gap moved: update tests/attack/KNOWN_GAPS.md (\"{entry}\")"
    );
}

// ── Information flow ───────────────────────────────────────────────────────────────────────
//
// Every program here is a tool whose only path from its input to its output goes through a value
// declared @Secret. `tool_main`'s result is the sink. The executed half shows one of them
// returning its input byte to the host.

/// KNOWN GAP, OPEN (`tests/attack/KNOWN_GAPS.md`, "A `for`-in loop variable is labelled once and
/// never re-floored"): the body stores a @Secret into the array's storage; `arr[i]` read back is
/// T001, the loop variable `x` of `for x in arr` is not. Written to FAIL when the gap is closed.
#[test]
fn known_gap_for_in_variable_is_not_refloored_after_a_secret_store() {
    let program = |head: &str, read: &str| {
        format!(
            "module tool;\n\
             pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 ! {{ Alloc }} {{\n\
             \x20   let out: i64 = alloc(1);\n\
             \x20   let s: i64 @Secret = load8(input_ptr);\n\
             \x20   let b: i64 = alloc(8);\n\
             \x20   let arr: [i64; 2] = [0, 0];\n\
             \x20   let mut total: i64 = 0;\n\
             \x20   {head} {{\n\
             \x20       store8(b + 20, s);\n\
             \x20       total = total + {read};\n\
             \x20   }}\n\
             \x20   store8(out, total);\n\
             \x20   return out * 4294967296 + 1;\n}}\n"
        )
    };
    assert_eq!(
        tool(&program("for i in 0..2", "arr[i]")),
        set(&["T001"]),
        "the refused twin: the same read spelled `arr[i]`"
    );
    assert_known_gap(
        tool(&program("for x in arr", "x")),
        "A `for`-in loop variable is labelled once and never re-floored",
    );
}

/// KNOWN GAP, OPEN ("Memory reclaimed from a region is handed out again as clean"): a @Secret
/// array lives and dies inside a region; the next `alloc` reuses its bytes and the tool hands
/// them to the host. The same byte stored into the returned buffer directly is T001.
#[test]
fn known_gap_region_reclaim_hands_back_secret_bytes_as_clean() {
    assert_eq!(
        tool(
            "module tool;\n\
             pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 ! { Alloc } {\n\
             \x20   let s: i64 @Secret = load8(input_ptr);\n\
             \x20   let out: i64 = alloc(16);\n\
             \x20   store8(out + 4, s);\n\
             \x20   return out * 4294967296 + 16;\n}\n"
        ),
        set(&["T001"]),
        "the refused twin: the secret stored into the returned buffer"
    );
    assert_known_gap(
        tool(
            "module tool;\n\
             pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 ! { Alloc } {\n\
             \x20   let s: i64 @Secret = load8(input_ptr);\n\
             \x20   region scratch(64) {\n\
             \x20       let k: [i64; 1] @Secret = [s];\n\
             \x20   };\n\
             \x20   let out: i64 = alloc(16);\n\
             \x20   return out * 4294967296 + 16;\n}\n",
        ),
        "Memory reclaimed from a region is handed out again as clean",
    );
}

/// KNOWN GAP, OPEN ("A pattern or loop variable that reuses a pointer's name gets the wrong
/// region"), first site: a `match` arm binds `out`, the arm ends, and the outer `out` has lost its
/// region, so the secret store through it reaches no returned pointer. Binding another name is
/// T001. `if let` and `while let` lower to the same `match`.
#[test]
fn known_gap_match_binding_reusing_a_pointer_name_drops_its_region() {
    let program = |binder: &str| {
        format!(
            "module tool;\n\
             pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 ! {{ Alloc }} {{\n\
             \x20   let out: i64 = alloc(1);\n\
             \x20   let s: i64 @Secret = load8(input_ptr);\n\
             \x20   match 7 {{\n\
             \x20       {binder} => {{ }}\n\
             \x20   }}\n\
             \x20   store8(out, s);\n\
             \x20   return out * 4294967296 + 1;\n}}\n"
        )
    };
    assert_eq!(
        tool(&program("other")),
        set(&["T001"]),
        "the refused twin: the arm binds a fresh name"
    );
    assert_known_gap(
        tool(&program("out")),
        "A pattern or loop variable that reuses a pointer's name gets the wrong region",
    );
}

/// The same entry, second site: a range-`for` variable named like an earlier pointer keeps that
/// pointer's region, so the store through it is attributed to the wrong buffer.
#[test]
fn known_gap_range_for_variable_reusing_a_pointer_name_keeps_the_stale_region() {
    let program = |variable: &str| {
        format!(
            "module tool;\n\
             pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 ! {{ Alloc }} {{\n\
             \x20   let p: i64 = alloc(1);\n\
             \x20   let buf: i64 = alloc(1);\n\
             \x20   let s: i64 @Secret = load8(input_ptr);\n\
             \x20   for {variable} in buf..buf + 1 {{\n\
             \x20       store8({variable}, s);\n\
             \x20   }}\n\
             \x20   return buf * 4294967296 + 1;\n}}\n"
        )
    };
    assert_eq!(
        tool(&program("q")),
        set(&["T001"]),
        "the refused twin: the loop variable has a fresh name"
    );
    assert_known_gap(
        tool(&program("p")),
        "A pattern or loop variable that reuses a pointer's name gets the wrong region",
    );
}

/// KNOWN GAP, OPEN ("A pointer rebuilt under control dependence carries no region"): `q` is
/// `out` copied one bit at a time under `if`, so the returned `q` names no region and the secret
/// stored through `out` is not seen at the sink. `q = q + out` is T001.
#[test]
fn known_gap_pointer_rebuilt_under_control_dependence_has_no_region() {
    let program = |copy: &str| {
        format!(
            "module tool;\n\
             pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 ! {{ Alloc }} {{\n\
             \x20   let out: i64 = alloc(1);\n\
             \x20   let s: i64 @Secret = load8(input_ptr);\n\
             \x20   let mut q: i64 = 0;\n\
             {copy}\
             \x20   store8(out, s);\n\
             \x20   return q * 4294967296 + 1;\n}}\n"
        )
    };
    assert_eq!(
        tool(&program("    q = q + out;\n")),
        set(&["T001"]),
        "the refused twin: the pointer copied by data flow"
    );
    assert_known_gap(
        tool(&program(
            "    let mut bit: i64 = 1;\n\
             \x20   let mut i: i64 = 0;\n\
             \x20   while i < 31 {\n\
             \x20       if (out & bit) != 0 {\n\
             \x20           q = q + bit;\n\
             \x20       } else { }\n\
             \x20       bit = bit * 2;\n\
             \x20       i = i + 1;\n\
             \x20   }\n",
        )),
        "A pointer rebuilt under control dependence carries no region",
    );
}

/// KNOWN GAP, OPEN ("A `let` label is not a floor for what the binding holds"), first site: a
/// local declared @Secret and then ASSIGNED takes the assigned value's label. Initialising it
/// with the same value is T001.
#[test]
fn known_gap_assignment_resets_a_declared_secret_label() {
    let program = |binding: &str| {
        format!(
            "module tool;\n\
             pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 ! {{ Alloc }} {{\n\
             \x20   let out: i64 = alloc(1);\n\
             {binding}\
             \x20   store8(out, key);\n\
             \x20   return out * 4294967296 + 1;\n}}\n"
        )
    };
    assert_eq!(
        tool(&program("    let key: i64 @Secret = load8(input_ptr);\n")),
        set(&["T001"]),
        "the refused twin: the declaration initialised with the value"
    );
    assert_known_gap(
        tool(&program(
            "    let mut key: i64 @Secret = 0;\n\
             \x20   key = load8(input_ptr);\n",
        )),
        "A `let` label is not a floor for what the binding holds",
    );
}

/// The same entry, second site: `let k: Key @Secret = Key { .. }` binds each field at the field
/// initialiser's label and drops the declared one.
#[test]
fn known_gap_record_let_drops_its_declared_label() {
    assert_eq!(
        tool(
            "module tool;\n\
             pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 ! { Alloc } {\n\
             \x20   let hi: i64 @Secret = load8(input_ptr);\n\
             \x20   let lo: i64 @Secret = load8(input_ptr + 1);\n\
             \x20   let out: i64 = alloc(2);\n\
             \x20   store8(out, hi);\n\
             \x20   store8(out + 1, lo);\n\
             \x20   return out * 4294967296 + 2;\n}\n"
        ),
        set(&["T001"]),
        "the refused twin: the two fields as two labelled locals"
    );
    assert_known_gap(
        tool(
            "module tool;\n\
             record Key { hi: i64, lo: i64 }\n\
             pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 ! { Alloc } {\n\
             \x20   let k: Key @Secret = Key { hi: load8(input_ptr), lo: load8(input_ptr + 1) };\n\
             \x20   let out: i64 = alloc(2);\n\
             \x20   store8(out, k.hi);\n\
             \x20   store8(out + 1, k.lo);\n\
             \x20   return out * 4294967296 + 2;\n}\n",
        ),
        "A `let` label is not a floor for what the binding holds",
    );
}

/// The same entry, third site: a heap-resident `let` declared @Secret raises the raw-load floor
/// by its INITIALISER's label, so a raw read of its storage is public when the initialiser was.
#[test]
fn known_gap_declared_secret_aggregate_does_not_floor_raw_loads() {
    let program = |binding: &str| {
        format!(
            "module tool;\n\
             pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 ! {{ Alloc }} {{\n\
             \x20   let out: i64 = alloc(1);\n\
             \x20   let b: i64 = alloc(8);\n\
             {binding}\
             \x20   let v: i64 = load8(b + 12);\n\
             \x20   store8(out, v);\n\
             \x20   return out * 4294967296 + 1;\n}}\n"
        )
    };
    assert_eq!(
        tool(&program(
            "    let s: i64 @Secret = load8(input_ptr);\n\
             \x20   let k: [i64; 1] @Secret = [s];\n"
        )),
        set(&["T001"]),
        "the refused twin: the element's own label is @Secret"
    );
    assert_known_gap(
        tool(&program(
            "    let k: [i64; 1] @Secret = [load8(input_ptr)];\n",
        )),
        "A `let` label is not a floor for what the binding holds",
    );
}

/// KNOWN GAP, OPEN ("`contains` with a `@SecretCT` needle is accepted"): the method lowers to a
/// scan that leaves at the first match; the same scan written out is T020.
#[test]
fn known_gap_contains_with_a_secret_ct_needle_is_accepted() {
    let program = |body: &str| {
        format!(
            "module tool;\n\
             fn has(a: [i64; 4], k: i64 @SecretCT) -> bool @SecretCT {{\n\
             {body}\
             \x20   return r;\n}}\n\
             pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 ! {{ Alloc }} {{\n\
             \x20   let out: i64 = alloc(1);\n\
             \x20   return out * 4294967296 + 1;\n}}\n"
        )
    };
    assert_eq!(
        tool(&program(
            "    let mut r: bool @SecretCT = false;\n\
             \x20   for i in 0..4 {\n\
             \x20       if a[i] == k { r = true; break; }\n\
             \x20   }\n"
        )),
        set(&["T020"]),
        "the refused twin: the early-exit scan written out"
    );
    assert_known_gap(
        tool(&program("    let r: bool @SecretCT = a.contains(k);\n")),
        "`contains` with a `@SecretCT` needle is accepted",
    );
}

// ── Capabilities ───────────────────────────────────────────────────────────────────────────

const FUEL_PRELUDE: &str = "module sigil;\ncap type Fuel { burn, query }\n";
const MAIN_WITH_FUEL: &str =
    "entry actor Main {\n    state { fuel: Fuel }\n    on Start() -> i64 { return 1; }\n}\n";

/// KNOWN GAP, OPEN ("A tuple turns a narrowed capability back into a full one"): a `.restrict`ed
/// capability handed to a full-authority sink is refused (C003 where Z3 runs, the kernel's I013
/// where it does not); the same capability put into a tuple and taken out again is accepted by
/// both, and certified `solver_verified: true` on a solver build. Records, enums and arrays
/// refuse a capability element (T183 and its siblings); tuples have no such gate.
#[test]
fn known_gap_a_tuple_restores_a_narrowed_capability() {
    let refused = if cfg!(feature = "solver") {
        set(&["C003"])
    } else {
        set(&["I013"])
    };
    let program = |body: &str| {
        format!(
            "{FUEL_PRELUDE}\
             fn needs_full(f: Fuel) -> i64 {{ return 1; }}\n\
             fn g(f: Fuel) -> i64 {{\n{body}}}\n\
             {MAIN_WITH_FUEL}"
        )
    };
    assert_eq!(
        module(&program("    return needs_full(f.restrict(burn));\n")),
        refused,
        "the refused twin: the narrowed capability passed directly"
    );
    assert_known_gap(
        module(&program(
            "    let t = (f.restrict(burn), 1);\n\
             \x20   let (r, n) = t;\n\
             \x20   return needs_full(r);\n",
        )),
        "A tuple turns a narrowed capability back into a full one",
    );
}

/// KNOWN GAP, OPEN ("A state capability moved in one handler is still usable in the next"):
/// `Start` gives `admin` to a child. Using it again in `Start` is O001; using it in `Tick`, which
/// runs afterwards, is accepted, and `Tick` mints under it.
#[test]
fn known_gap_a_state_capability_moved_in_start_still_mints_in_a_later_handler() {
    let program = |start_tail: &str, tick: &str| {
        format!(
            "module sigil;\n\
             cap type Admin {{}}\n\
             cap type Token mintable_by Admin {{}}\n\
             record Res {{ id: i64 }}\n\
             fn spend(t: Token) -> i64 ! {{}} {{ return 9; }}\n\
             actor Holder {{\n\
             \x20   init(a: Admin) {{}}\n\
             \x20   on Ping() -> i64 {{ return 0; }}\n}}\n\
             entry actor Main {{\n\
             \x20   state {{ admin: Admin }}\n\
             \x20   on Start() -> i64 {{\n\
             \x20       let _h = spawn::<Holder>(admin);\n\
             {start_tail}\
             \x20   }}\n\
             {tick}}}\n"
        )
    };
    let mint_under_admin = "let out = grant(&admin, fn(a: &Admin) -> i64 {\n\
         \x20           let r = Res { id: 1 };\n\
         \x20           let t = mint Token for r;\n\
         \x20           return spend(t);\n\
         \x20       });\n\
         \x20       return out;\n";
    assert_eq!(
        module(&program(&format!("        {mint_under_admin}"), "")),
        set(&["O001"]),
        "the refused twin: the moved field used again in the same handler"
    );
    assert_known_gap(
        module(&program(
            "        return 1;\n",
            &format!("    on Tick(n: i64) -> i64 {{\n        {mint_under_admin}    }}\n"),
        )),
        "A state capability moved in one handler is still usable in the next",
    );
}

/// KNOWN GAP, OPEN ("A second state field of one capability type is never initialised"): a
/// capability field needs an `init` parameter of its type, and ONE parameter satisfies any
/// number of fields. `b` below has no source and is drawn from. With no parameter at all the
/// field is refused. The refused code sits in `docs/diagnostic-test-gaps.txt`; it is spelled with
/// `concat!` so this illustration does not move the census pins (CLAUDE.md, "Code-shaped
/// tokens"), and a later change that wants the reference can claim it there.
#[test]
fn known_gap_a_second_capability_state_field_is_never_initialised() {
    let program = |fields: &str, init: &str, handler: &str| {
        format!(
            "{FUEL_PRELUDE}\
             actor Sub {{\n    init(f: Fuel) {{}}\n    on Ping() -> i64 {{ return 0; }}\n}}\n\
             actor Vault {{\n\
             \x20   state {{ {fields} }}\n\
             \x20   init({init}) {{}}\n\
             \x20   on Use() -> i64 {{\n{handler}        return 1;\n    }}\n}}\n\
             {MAIN_WITH_FUEL}"
        )
    };
    assert_eq!(
        module(&program("a: Fuel", "", "")),
        set(&[concat!("T09", "2")]),
        "the refused twin: a capability field and no init parameter"
    );
    assert_known_gap(
        module(&program(
            "a: Fuel, b: Fuel",
            "f: Fuel",
            "        let d = b.draw(5);\n        let s = spawn::<Sub>(d);\n",
        )),
        "A second state field of one capability type is never initialised",
    );
}

/// KNOWN GAP, OPEN ("`draw` yields any number of capabilities from a `Declassify`"): a handler
/// may not consume its state capability (C010), but each `d.draw(1)` is a fresh capability the
/// handler may spend, and `draw` does not consume `d`. `lang-ref.md` calls `Declassify` linear.
#[test]
fn known_gap_draw_multiplies_a_declassify_capability() {
    let program = |releases: &str| {
        format!(
            "module sigil;\n\
             cap type Declassify {{}}\n\
             entry actor Main {{\n\
             \x20   state {{ d: Declassify }}\n\
             \x20   on Start() -> i64 {{ return 1; }}\n\
             \x20   on Tick(n: i64) -> i64 {{\n\
             \x20       let s: i64 @Secret = n;\n\
             {releases}\
             \x20   }}\n}}\n"
        )
    };
    assert_eq!(
        module(&program(
            "        let a: i64 = declassify(s, d);\n        return a;\n"
        )),
        set(&["C010"]),
        "the refused twin: the state capability spent directly"
    );
    assert_known_gap(
        module(&program(
            "        let a: i64 = declassify(s, d.draw(1));\n\
             \x20       let b: i64 = declassify(s, d.draw(1));\n\
             \x20       return a + b;\n",
        )),
        "`draw` yields any number of capabilities from a `Declassify`",
    );
}

/// KNOWN GAP, OPEN ("A narrowed `Admin` still satisfies the mint gate"): the gate asks for any
/// `&Admin` in scope (T273 without one) and does not read the borrow's authority mask, so an
/// `Admin` narrowed to `other`, with `mint_tok` removed, still mints.
#[test]
fn known_gap_a_narrowed_admin_still_mints() {
    let program = |maker: &str, caller: &str| {
        format!(
            "module sigil;\n\
             cap type Admin {{ mint_tok, other }}\n\
             cap type Token mintable_by Admin {{}}\n\
             record Res {{ id: i64 }}\n\
             fn spend(t: Token) -> i64 {{ return 9; }}\n\
             fn make({maker}) -> i64 {{\n\
             \x20   let r = Res {{ id: 1 }};\n\
             \x20   let t = mint Token for r;\n\
             \x20   return spend(t);\n}}\n\
             {caller}\
             entry actor Main {{ state {{ admin: Admin }} on Start() -> i64 {{ return 1; }} }}\n"
        )
    };
    assert_eq!(
        module(&program("", "")),
        set(&["T273"]),
        "the refused twin: no `Admin` borrow in scope"
    );
    assert_known_gap(
        module(&program(
            "a: &Admin",
            "fn caller(a: Admin) -> i64 {\n    let n = a.restrict(other);\n    return make(&n);\n}\n",
        )),
        "A narrowed `Admin` still satisfies the mint gate",
    );
}

/// KNOWN GAP, OPEN ("Sibling draws and a second `slot_take` are caught only at run time"), the
/// slot half: one capability consumed twice is O001; put into a slot and taken twice it is
/// accepted, and the second take traps when run.
#[test]
fn known_gap_a_second_slot_take_is_accepted() {
    let program = |body: &str| {
        format!(
            "{FUEL_PRELUDE}\
             fn take(f: Fuel) -> i64 {{ return 1; }}\n\
             fn g(f: Fuel) -> i64 {{\n{body}}}\n\
             {MAIN_WITH_FUEL}"
        )
    };
    assert_eq!(
        module(&program("    return take(f) + take(f);\n")),
        set(&["O001"]),
        "the refused twin: the capability consumed twice with no slot"
    );
    assert_known_gap(
        module(&program(
            "    let s = slot_new::<Fuel>();\n\
             \x20   slot_put(s, f);\n\
             \x20   let a: Fuel = slot_take(s);\n\
             \x20   let b: Fuel = slot_take(s);\n\
             \x20   return take(a) + take(b);\n",
        )),
        "Sibling draws and a second `slot_take` are caught only at run time",
    );
}

/// The same entry, the quantity half: a draw larger than its source is C002 where Z3 runs, but
/// two sibling draws of 6 from a source of 10 are accepted; the second traps when run
/// (`InsufficientFuel`). The refused twin needs the solver, so it is asserted on that lane only;
/// the accepted program is accepted on both.
#[test]
fn known_gap_sibling_draws_are_not_summed() {
    let program = |draws: &str| {
        format!(
            "module sigil;\n\
             cap type Fuel {{}}\n\
             actor Worker {{ init(f: Fuel) {{}} on Ping() -> i64 {{ return 0; }} }}\n\
             entry actor Main {{\n\
             \x20   state {{ fuel: Fuel }}\n\
             \x20   on Start() -> i64 {{\n\
             \x20       let a = fuel.draw(10);\n\
             {draws}\
             \x20       return 1;\n\
             \x20   }}\n}}\n"
        )
    };
    if cfg!(feature = "solver") {
        assert_eq!(
            module(&program(
                "        let b = a.draw(20);\n        let w1 = spawn::<Worker>(b);\n"
            )),
            set(&["C002"]),
            "the refused twin: one draw larger than its source"
        );
    }
    assert_known_gap(
        module(&program(
            "        let b = a.draw(6);\n\
             \x20       let c = a.draw(6);\n\
             \x20       let w1 = spawn::<Worker>(b);\n\
             \x20       let w2 = spawn::<Worker>(c);\n",
        )),
        "Sibling draws and a second `slot_take` are caught only at run time",
    );
}

// ── Type checker ───────────────────────────────────────────────────────────────────────────

/// KNOWN GAP, OPEN ("A pattern's enum name is not checked against the scrutinee's type"): a `B`
/// VALUE where an `A` is expected is T071; a `B` PATTERN on an `A` scrutinee is accepted, and the
/// arm that runs is chosen by tag number (the executed half shows `A::Deny` taking `B::Allow`).
/// A pattern naming an enum that does not exist is accepted too.
#[test]
fn known_gap_a_pattern_enum_is_not_checked_against_the_scrutinee() {
    let program = |argument: &str, enum_in_pattern: &str| {
        format!(
            "module tool;\n\
             enum A {{ Deny, Allow }}\n\
             enum B {{ Allow, Deny }}\n\
             fn decide(a: A) -> i64 {{\n\
             \x20   match a {{\n\
             \x20       {enum_in_pattern}::Allow => {{ return 1; }},\n\
             \x20       {enum_in_pattern}::Deny => {{ return 0; }}\n\
             \x20   }}\n\
             \x20   return 9;\n}}\n\
             pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {{\n\
             \x20   let v: {argument} = {argument}::Deny;\n\
             \x20   return 0 - (decide(v) + 100);\n}}\n"
        )
    };
    assert_eq!(
        tool(&program("B", "A")),
        set(&["T071"]),
        "the refused twin: a `B` value passed where an `A` is expected"
    );
    let entry = "A pattern's enum name is not checked against the scrutinee's type";
    assert_known_gap(tool(&program("A", "B")), entry);
    assert_known_gap(tool(&program("A", "Nope")), entry);
}

/// KNOWN GAP, OPEN ("Compound assignment on a field or element does not check its operator"):
/// `o.p = o.p + y` on records is T054; `arr[0] += y` is accepted, because a compound assignment
/// to a field or element checks only that the two sides have compatible types.
#[test]
fn known_gap_compound_assignment_on_a_place_ignores_its_operator() {
    assert_eq!(
        tool(
            "module tool;\n\
             record In { a: i64, b: i64 }\n\
             record Out { p: In, k: i64 }\n\
             pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {\n\
             \x20   let x = In { a: 1, b: 40 };\n\
             \x20   let y = In { a: 2, b: 50 };\n\
             \x20   let o = Out { p: x, k: 7 };\n\
             \x20   o.p = o.p + y;\n\
             \x20   let q = o.p;\n\
             \x20   return 0 - (q.a * 1000 + q.b);\n}\n"
        ),
        set(&["T054"]),
        "the refused twin: the same operator written out"
    );
    assert_known_gap(
        tool(
            "module tool;\n\
             record In { a: i64, b: i64 }\n\
             pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {\n\
             \x20   let x = In { a: 1, b: 2 };\n\
             \x20   let y = In { a: 3, b: 4 };\n\
             \x20   let arr: [In; 1] = [y];\n\
             \x20   arr[0] += y;\n\
             \x20   arr[0] -= x;\n\
             \x20   let q = arr[0];\n\
             \x20   return 0 - (q.a * 1000 + q.b);\n}\n",
        ),
        "Compound assignment on a field or element does not check its operator",
    );
}

const FILE_STATES: &str = "module tool;\n\
     state File { Open, Closed }\n\
     record File<@S> { fd: i64 }\n\
     fn open() -> File<Open> { return File { fd: 1 }; }\n\
     fn shut(f: File<Open>) -> File<Closed> { return File { fd: 0 }; }\n";

/// KNOWN GAP, OPEN ("A method call's receiver is not checked against the method's `self` type"):
/// a free function taking `File<Open>` refuses a `File<Closed>` (T266); the same body as a method
/// of `impl File<Open>` accepts it, because methods are looked up by the bare type name.
#[test]
fn known_gap_a_method_receiver_is_not_checked_against_self() {
    let program = |definition: &str, call: &str| {
        format!(
            "{FILE_STATES}{definition}\
             pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 ! {{ Alloc }} {{\n\
             \x20   let c: File<Closed> = shut(open());\n\
             \x20   return 0 - {call};\n}}\n"
        )
    };
    assert_eq!(
        tool(&program(
            "fn readx(f: File<Open>) -> i64 { return f.fd + 100; }\n",
            "readx(c)"
        )),
        set(&["T266"]),
        "the refused twin: the same body as a free function"
    );
    assert_known_gap(
        tool(&program(
            "impl File<Open> {\n    fn readx(self: File<Open>) -> i64 { return self.fd + 100; }\n}\n",
            "c.readx()",
        )),
        "A method call's receiver is not checked against the method's `self` type",
    );
}

/// KNOWN GAP, OPEN ("Typestate states and capability deadlines are missing from the instance
/// key"), the typestate half: `via<T>` instantiated at `Door<Locked>` alone is T266 inside its
/// body; instantiated at `Door<Unlocked>` first, the second call reuses that instance. This is a
/// route into "Two instances of one generic share an instance key" that the fix planned there
/// (function types, an associated function's own parameters) does not cover.
#[test]
fn known_gap_typestate_is_missing_from_the_instance_key() {
    let program = |calls: &str| {
        format!(
            "module tool;\n\
             state Door {{ Locked, Unlocked }}\n\
             record Door<@S> {{ id: i64 }}\n\
             fn mk() -> Door<Locked> {{ return Door {{ id: 5 }}; }}\n\
             fn unlock(d: Door<Locked>) -> Door<Unlocked> {{ return Door {{ id: d.id + 1 }}; }}\n\
             fn enter(d: Door<Unlocked>) -> i64 {{ return d.id * 100; }}\n\
             fn via<T>(d: T) -> i64 {{ return enter(d); }}\n\
             pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {{\n\
             {calls}}}\n"
        )
    };
    assert_eq!(
        tool(&program(
            "    let l: Door<Locked> = mk();\n    return 0 - via(l);\n"
        )),
        set(&["T266"]),
        "the refused twin: the generic instantiated at the locked state alone"
    );
    assert_known_gap(
        tool(&program(
            "    let u: Door<Unlocked> = unlock(mk());\n\
             \x20   let a: i64 = via(u);\n\
             \x20   let l: Door<Locked> = mk();\n\
             \x20   let b: i64 = via(l);\n\
             \x20   return 0 - (a * 1000 + b);\n",
        )),
        "Typestate states and capability deadlines are missing from the instance key",
    );
}

/// REGRESSION, the same entry's capability half, CLOSED by refusal before this file landed
/// (remediation car C7's backstop, #887). `Approval(2025)` cannot satisfy a parameter that needs
/// `Approval(2030)` (T195). On `ebee71b3` it was accepted once an `Approval(2030)` instance of the
/// same generic existed, because a capability's deadlines are not in the instance key. The
/// backstop refuses a key already bound to other type arguments, and its comparison sees the
/// deadlines, so the second instance is exactly T285. The two are refused, not told apart.
#[test]
fn a_capability_deadline_under_a_reserved_instance_key_is_refused() {
    let program = |first_caller: &str| {
        format!(
            "module tool;\n\
             cap type Approval(deadline_ms: i64) {{}}\n\
             fn use_before_2030(c: Approval(2030)) -> i64 {{ return 1; }}\n\
             fn via<T>(c: T) -> i64 {{ return use_before_2030(c); }}\n\
             {first_caller}\
             fn b(c: Approval(2025)) -> i64 {{ return via(c); }}\n\
             pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {{ return 0 - 7; }}\n"
        )
    };
    assert_eq!(
        tool(&program("")),
        set(&["T195"]),
        "the refused twin: the shorter deadline alone"
    );
    assert_eq!(
        tool(&program(
            "fn a(c: Approval(2030)) -> i64 { return via(c); }\n",
        )),
        set(&["T285"]),
        "the shorter deadline asked for under the key the longer one reserved"
    );
}

/// KNOWN GAP, OPEN ("Function-type parameters are compared in the wrong direction"): a closure
/// that takes a pure `Fn() -> i64` is accepted where the parameter type promises to hand it a
/// `Fn() -> i64 ! { Log }`, so a `tool_main` with no effects runs a `Log` function. Passing the
/// effectful closure for a pure parameter directly is T071.
#[test]
fn known_gap_function_type_parameters_are_compared_in_the_wrong_direction() {
    assert_eq!(
        tool(
            "#[ring(outer)]\n\
             module tool;\n\
             effect Log;\n\
             fn logs() -> i64 ! { Log } { return 9; }\n\
             fn call(h: Fn() -> i64) -> i64 { return h(); }\n\
             pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {\n\
             \x20   let lg = fn() -> i64 { return logs(); };\n\
             \x20   return 0 - call(lg);\n}\n"
        ),
        set(&["T071"]),
        "the refused twin: the `Log` closure passed for a pure parameter"
    );
    assert_known_gap(
        tool(
            "#[ring(outer)]\n\
             module tool;\n\
             effect Log;\n\
             fn logs() -> i64 ! { Log } { return 9; }\n\
             fn run(k: Fn(Fn() -> i64 ! { Log }) -> i64, lg: Fn() -> i64 ! { Log }) -> i64 { return k(lg); }\n\
             pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {\n\
             \x20   let lg = fn() -> i64 { return logs(); };\n\
             \x20   let g = fn(h: Fn() -> i64) -> i64 { return h(); };\n\
             \x20   return 0 - run(g, lg);\n}\n",
        ),
        "Function-type parameters are compared in the wrong direction",
    );
}

// ── Effects, visibility and names ──────────────────────────────────────────────────────────

/// KNOWN GAP, OPEN ("`alloc` is charged to a row only when the program names `Alloc`"): the
/// intrinsic is charged through a registry lookup of the NAME `Alloc`, which exists only if some
/// row or declaration spells it. The certificate half is in the CLI crate's file.
#[test]
fn known_gap_alloc_is_uncharged_when_no_row_names_it() {
    let program = |declaration: &str| {
        format!(
            "#[ring(outer)]\n\
             module m;\n\
             {declaration}\
             pub fn boot() -> i64 ! {{}} {{ return alloc(8); }}\n"
        )
    };
    assert_eq!(
        module(&program("effect Alloc;\n")),
        set(&["E001"]),
        "the refused twin: the same function once `Alloc` is declared"
    );
    assert_known_gap(
        module(&program("")),
        "`alloc` is charged to a row only when the program names `Alloc`",
    );
}

/// REGRESSION, CLOSED by remediation car C8's third commit ("A free function named like a
/// mangled method defeats the effect check"): the effect check looked a callee up by name and
/// took the first match, so the free function `R__go` (no effects) answered for the method
/// `R::go ! { NetIO }`, which is what the emitted call reached, and the program was accepted.
/// Name resolution files a method by its mangled name with the module's item names now, so the
/// pair is refused at its two declarations (N002) before the effect check runs, with the row
/// declared or not; the twin with no shared name is E001 as before.
#[test]
fn a_function_named_like_a_mangled_method_is_refused_at_its_declaration() {
    let program = |shadow: &str| {
        format!(
            "#[ring(outer)]\n\
             module tool;\n\
             effect NetIO;\n\
             fn eff() -> i64 ! {{ NetIO }} {{ return 7; }}\n\
             record R {{ x: i64 }}\n\
             {shadow}\
             impl R {{ pub fn go(self: R) -> i64 ! {{ NetIO }} {{ return eff(); }} }}\n\
             pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {{\n\
             \x20   let r: R = R {{ x: 1 }};\n\
             \x20   return 0 - r.go();\n}}\n"
        )
    };
    assert_eq!(
        tool(&program("")),
        set(&["E001"]),
        "the refused twin: no free function shares the method's mangled name"
    );
    let closed = "a regression: the free function `R__go` beside the method `R::go` is refused at \
                  its declaration (N002), before the effect check could take the first function \
                  of that name";
    assert_eq!(
        tool(&program("fn R__go(self: R) -> i64 { return 1; }\n")),
        set(&["N002"]),
        "{closed}"
    );
    assert_eq!(
        tool(&program(
            "fn R__go(self: R) -> i64 ! { NetIO } { return 1; }\n"
        )),
        set(&["N002"]),
        "{closed}, the free function's row declared"
    );
}

/// KNOWN GAP, OPEN ("Privacy is enforced for free functions only"): `lang-ref.md` says items are
/// private by default. A private free function is T155 (qualified) or T062 (bare) from another
/// module; a private record, its private method and a private associated function are not.
#[test]
fn known_gap_privacy_is_enforced_for_free_functions_only() {
    let private_function = |call: &str| {
        format!(
            "module a;\n\
             fn hidden() -> i64 {{ return 1; }}\n\
             pub fn mk() -> i64 {{ return 1; }}\n\
             module b;\n\
             use a;\n\
             pub fn boot() -> i64 {{ return {call}; }}\n"
        )
    };
    assert_eq!(
        module(&private_function("a::hidden()")),
        set(&["T155"]),
        "the refused twin: a private free function, qualified"
    );
    assert_eq!(
        module(&private_function("hidden()")),
        set(&["T062"]),
        "the refused twin: a private free function, bare"
    );
    let entry = "Privacy is enforced for free functions only";
    assert_known_gap(
        tool(
            "module tool;\n\
             use lib;\n\
             pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { let h = H { k: 1 }; return 0 - h.secret(); }\n\
             module lib;\n\
             record H { k: i64 }\n\
             impl H {\n    fn secret(self: H) -> i64 { return self.k + 100; }\n}\n\
             pub fn unused() -> i64 { return 0; }\n",
        ),
        entry,
    );
    assert_known_gap(
        tool(
            "module tool;\n\
             pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { return 0 - H::mk(); }\n\
             module lib;\n\
             record H { k: i64 }\n\
             impl H { fn mk() -> i64 { return 42; } }\n\
             pub fn unused() -> i64 { return 0; }\n",
        ),
        entry,
    );
}

/// KNOWN GAP, OPEN ("The `str_from_raw` gate is a module-name check"): the primitive is refused
/// outside the module NAMED `string` (T257), and a user program may name its own module that.
/// `vec_load` with a `Vec<str>` witness forges a `str` from any module.
#[test]
fn known_gap_a_user_module_named_string_may_forge_a_str() {
    let program = |name: &str| {
        format!(
            "module tool;\n\
             use {name};\n\
             pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {{\n\
             \x20   let s: str = {name}::forge(0, 7000000);\n\
             \x20   return 0 - s.len();\n}}\n\
             module {name};\n\
             pub fn forge(p: i64, n: i64) -> str {{\n\
             \x20   return str_from_raw(p, n);\n}}\n"
        )
    };
    assert_eq!(
        tool(&program("text")),
        set(&["T257"]),
        "the refused twin: the same call from a module with another name"
    );
    let entry = "The `str_from_raw` gate is a module-name check";
    assert_known_gap(tool(&program("string")), entry);
    assert_known_gap(
        tool(
            "module tool;\n\
             pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 ! { Alloc } {\n\
             \x20   let cell: i64 = alloc(8);\n\
             \x20   let v: Vec<str> = Vec::new();\n\
             \x20   let s: str = vec_load(cell, 0, 1, v);\n\
             \x20   return 0 - s.len();\n}\n",
        ),
        entry,
    );
}
