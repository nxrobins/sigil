# Attack Test Suite — Known Gaps

## Attack 06: Escalation via Restriction Aliasing

**Status:** Phase 2A.6 M1 shipped (authority parsing + restriction masks). M2 (Z3 bitvector constraints) pending Z3 availability.

**Vector:** Pass a `.restrict()`-attenuated capability to a function expecting the unrestricted base type.

**Phase 2A.6 fix (in progress):** Z3 bitvector authority tracking. Each cap VarId gets a BV<32> representing its authority mask. `.restrict(query)` narrows the mask via AND. At every sink (Call, Spawn, SerializeMessage, Return), Z3 asserts `(auth AND full) == full`. UNSAT → C003 error with counterexample.

**M1 shipped:** Cap types declare authorities (`cap type Fuel { consume, split, query }`). Restriction parsed as compile-time identifier, resolved to bitmask. AIR carries `restriction_mask: u32`.

**M2 remaining:** Z3 constraints in `z3_capability.rs` (feature-gated behind `solver`). Requires Z3 headers on disk.

---

## Attack 06b: Escalation via Aggregate Smuggling — CLOSED in step 25

**Status:** Closed at the type-check pass via T183 (step 25 of the
supremum loop, axis 2). The Z3 Phase 2B SMT memory model is no longer
needed to defend against the source-level smuggling vector — caps are
forbidden from appearing in record fields, full stop.

**Original vector:**
```sigil
let restricted = fuel.restrict(query);
let wrapper = MyRecord { cap: restricted };
let extracted = wrapper.cap;
needs_full_fuel(extracted);  // Z3 sees LoadField → defaults to full_mask
```

**Why it escaped (pre-step-25):** The Z3 blanket source rule assigns
`full_mask` to any cap variable that isn't the destination of
CapRestrict, CapSplit, or Assign(Var). `LoadField` falls into the
"all other" bucket, so capabilities loaded from records got full
authority regardless of what was stored. This earlier doc claimed the
parser rejected cap-typed record fields, but that defense was an
illusion — the parser only rejected the literal field name `cap` (a
reserved keyword); a field named `f: Fuel` (or any other non-keyword
name) compiled cleanly. The smuggling vector was live for any user
who didn't happen to name their field `cap`.

**Step 25 fix:** `validate_records_no_cap_fields` in `type_check.rs`
walks every record definition and emits T183 if any field's type
contains a cap (directly, or via a generic instantiation / array
element). Fixture: `crates/sigil-compiler/tests/fixtures/T183.sigil`.
Message-content test: `diagnostic_messages.rs::t183_message_names_record_and_field_and_type`.

**Step 27 companion fix (T184):** the enum-variant payload channel
is the parallel smuggling vector. An enum like
`enum CapBox { Wrapped(Fuel), Empty }` allows wrapping a restricted
cap, then pattern-matching it out — the destructure binding is a
fresh source that Z3's authority tracker treats as full_mask,
losing the restriction provenance. `validate_enums_no_cap_payloads`
in `type_check.rs` walks every enum and emits T184 if any variant
payload contains a cap. Fixture:
`crates/sigil-compiler/tests/fixtures/T184.sigil`. Message-content
test: `diagnostic_messages.rs::t184_message_names_enum_variant_and_payload_type`.
The T184 message cross-references T183 so a user who hits one rule
can see the related one.

**Future work — Phase 2B SMT memory model:** still useful if Sigil
ever wants to allow caps in records or enum payloads (e.g., for
actor-internal record-of-caps state). The model would let LoadField
and EnumExtract track per-field/per-variant authority precisely
instead of defaulting to full_mask, unblocking the expressiveness
gain without re-opening the smuggling gap. Not required for today's
safety story.

---

## Attack 06c: Escalation via Slot Aliasing — CLOSED (C013)

**Status:** Closed by the structural, solver-independent slot escape gate
(`crates/sigil-compiler/src/slot_escape.rs`, C013). Residual risk row
SR-020 in `docs/RESIDUAL_RISKS.md`; claim 51 in `docs/CLAIMS.md`.

**Vector:** `Slot<Cap>` is non-linear and aliasable. Put a `.restrict()`ed
cap into a slot through an ALIAS — a callee's `Slot<Fuel>` parameter, the
same actor-state slot in another handler, or `let s2 = s` — then take
through the original variable and pass the taken cap to a function that
requires full authority:

```sigil
fn fill(s: Slot<Fuel>, c: Fuel) -> i64 {
    let n = c.restrict(burn);
    slot_put(s, n);            // invisible to the caller's take
    return 0;
}
// caller: fill(s, full1); let taken = slot_take(s); use_full(taken);
//         slot_put(s, full2);   // makes the caller's own meet {full}
```

**Why it escaped:** both authority checkers key a slot's contents on the
TAKING function's own AIR variable. The Z3 rule meets only the `slot_put`s
made through the take's own variable inside the same function (`BV 0` when
there are none), and the linked Lean verifier binds a slot parameter or
state slot to an occupied cell at the type's full ceiling. A put through
an alias is outside both, so when the taker also puts a full cap through
its own name, the meet is {full} and the sink accepts the restricted cap.
The runtime has no facet semantics (restrict is an identity alias), so
nothing backstopped it. Without the taker's own full put the Z3 meet is
empty and fails closed (C003) — that sibling was over-rejected, not
laundered.

**Fix:** reject the PUT. A possibly-restricted cap (a `.restrict`ed value,
a `slot_take` result, or anything without a full-authority origin) may
only be put into a slot created by `slot_new` in the same function and
used nowhere else but `slot_put`/`slot_take` there. Every aliasable slot
therefore holds only full puts, which is exactly what makes "checked at
the ceiling" and "meet of my own puts, else 0" sound — the Z3 constraint
shape and the Lean cell binding stay as they are. The documented
cross-handler pattern (a handler putting its own full payload parameter
into a state slot, `z3_corpus/18_inter_actor_3_of_3.sigil`) is unaffected.
Sound alternative for authors: put the full cap, restrict after the take.

Tests: `crates/sigil-compiler/tests/slot_alias_escape.rs` (default lane,
exact code sets, SC-P4 anti-stub) and `slot_alias_meet.rs` (solver lane:
the prover alone is pinned as still accepting the aliased put; the
pipeline rejects it). Fixture: `crates/sigil-compiler/tests/fixtures/C013.sigil`.

## Attack 06d: Escalation via an Init-Narrowed State Capability — CLOSED (C014)

**Status:** Closed by the state-cap origin gate in the same module
(`crates/sigil-compiler/src/slot_escape.rs`, C014). Residual risk row
SR-021 in `docs/RESIDUAL_RISKS.md`; claim 52 in `docs/CLAIMS.md`.

**Vector:** every authority checker classifies a capability read from a
cap-typed actor-state field as FULL — the slot escape gate's state-read
origin (06c), the Z3 prover's full mask for a state-read cap variable, and
the Lean verifier's cell binding — but nothing checked what `init` stored
there. Narrow the capability in `init`, then sink a `draw` off the field:

```sigil
actor Vault {
    state { hold: Slot<Fuel>, fuel: Fuel }
    init(h: Slot<Fuel>, f: Fuel) { fuel = f.restrict(burn); }   // stored narrow
    on Use() -> i64 { return use_full(fuel.draw(10)); }        // read as full
    on Fill() -> i64 { slot_put(hold, fuel.draw(10)); return 1; } // 06c silent
    on Drain() -> i64 { let t: Fuel = slot_take(hold); return use_full(t); }
}
```

Both the direct form and the state-slot relay compiled on `main` (pinned
ae026aec) and on the C013 branch before this gate.

**Why it escaped:** the type checker makes a non-`mut` state field writable
only in `init` (T123) and forbids a `mut` cap field (C011), so "state caps
are frozen after `init`" was true — but frozen at whatever authority `init`
chose. `init`'s PARAMETERS are spawn sinks and therefore full; the VALUE
stored may be a `.restrict` result, a `slot_take` result, a closure or FFI
result. C013 then trusted the state read as full and waved the narrow
`draw` through into the state slot.

**Fix:** reject the STORE. Every `AirStmt::StateWrite` whose value is a
capability must have an origin the C013 classifier accepts — a bare `init`
parameter, `mint`, a state read or a direct call result, through
`let`/`draw`/`split` — in `init` and in every handler alike (the gate does
not rely on T123/C011 running first). Storing the bare parameter or a `draw`
off it compiles; the empty-`init` positional population
(`init(f: Fuel) {}`, runtime-written from the spawn arguments) carries no
store and is unaffected. Sound alternative for authors: store the
parameter, restrict the value read from the field at the point of use.

Tests: `crates/sigil-compiler/tests/state_cap_origin.rs` (exact code sets,
SC-P4 planted-restrict anti-stub, no lane `cfg`: its solver-lane run is
CI's) and `slot_escape::tests` (AIR-level, including the handler store).
Fixture: `crates/sigil-compiler/tests/fixtures/C014.sigil`.

---

## CT008: Variable shift by a `@SecretCT` amount — CLOSED by T034 (2026-09-30)

**Status:** Closed at the taint pass via `T034` (branch `p2/ct008`,
2026-09-30; author decision 2026-09-30 to fix before the paper
submission rather than narrow the paper's claim). The gap was measured
2026-09-20 against main `ae026aec` with `sigil check --json` and
recorded here open. The rule lives beside CT007's `T026` arm in
`taint_check.rs` (`compute_expr_taint`, `Binary`): a `<<` / `>>` whose
AMOUNT (right operand) carries `@SecretCT` is rejected; the shifted
VALUE is exempt because a shift by a `@Public` count has a count-only
latency and is how constant-time code masks and rotates a secret. The
check is on the label, so `let`-copied and arithmetic-derived amounts
and the compound `<<=` / `>>=` forms (same `Binary` node) are covered.
The value-side exemption is a machine-width (`i32`/`u32`/`i64`/`u64`)
statement. The taint pass runs before the formal gate, so a `u256`
`@SecretCT` AMOUNT is `{T034}` like any other width; a `u256`
`@SecretCT` VALUE shifted by a `@Public` amount passes this rule and is
then refused by the formal gate as `I013` on the `u256_shl`/`u256_shr`
lowering. Measured 2026-09-30 with `sigil check --json`: secret value +
public amount `{I013}` on `ae026aec` and on this branch; public value +
secret amount `{I013}` on `ae026aec`, `{T034}` on this branch. No
`u256` shift touching `@SecretCT` compiles.
Owner: the constant-time spec (`docs/specs/secret-ct.md` §3, row
CT008). Review point: any change to that `Binary` arm, to the parser's
`compound_assign_op`, or a new shift-shaped operator (a rotate
intrinsic would need the same amount rule).

**Pinned by** (all exact code sets, `crates/sigil-compiler/tests/taint_constant_time.rs`):
`ct008_shl_by_secret_ct_amount_rejected`,
`ct008_shr_by_secret_ct_amount_rejected`,
`ct008_shift_by_secret_ct_amount_rejected_for_i32_and_u64`,
`ct008_shift_with_both_operands_secret_ct_rejected`,
`ct008_let_copied_secret_ct_amount_rejected`,
`ct008_arithmetic_derived_secret_ct_amount_rejected`,
`ct008_compound_shift_assign_by_secret_ct_amount_rejected` (all `{T034}`;
the compound test shifts a `@Public` value so it pins the AMOUNT operand
specifically — the write-back of the `@SecretCT` result is a flow-sensitive
rebind of the local, not a `T001` sink);
`ct008_secret_ct_value_shifted_by_public_amount_accepted`,
`ct008_public_shift_accepted`,
`ct008_secret_non_ct_amount_is_not_a_ct_violation` (accepted controls);
`ct008_anti_stub_planted_secret_ct_amount_in_the_accepted_shape_is_detected`
(SC-P4); `t034_message_and_hint_name_the_amount_and_the_sound_alternative`;
plus the dedicated fixture `fixtures/T034.sigil` (parity manifest row,
`registry_wired`). Measured on this branch's CLI vs `ae026aec`: the
shift-by-secret probes move `ok → {T034}`; the `/` control stays
`{T026}`; the value-side and public controls stay accepted.

**Original vector:** `docs/specs/secret-ct.md` reserved CT008 as "no current
source operator". That reason is false: `<<` and `>>` parse
(`parser.rs`, `Shl`/`Shr`) and type-check on `i32`/`u32`/`i64`/`u64`.
Neither the taint pass (which checks only `/`, `T026`) nor the formal
gate (whose policy classes have no shift class) rejects a `@SecretCT`
shift AMOUNT, so this compiles clean with an empty diagnostic set:

```sigil
#[ring(outer)] module ext;
fn f(a: i64, n: i64 @SecretCT) -> i64 @SecretCT ! {} {
    return a << n;
}
```

The same holds for `>>`, for `u64` and `i32`, and for both operands
`@SecretCT`. Controls: the same shape with `/` in place of `<<` is
rejected with exactly `{T026}`, and a `@SecretCT` VALUE shifted by a
`@Public` amount compiles (that one is fine: the amount, not the
value, is what a barrel-shifter-less core leaks).

**Why it matters:** a data-dependent shift count is variable-time on
cores without a barrel shifter (and on some microcoded paths), which
is exactly the class the `@SecretCT` sublattice claims to reject
("variable-time operations on secret-tainted operands"). Wasm engines
compile `i64.shl` to a native shift, so on mainstream x86-64/AArch64
hosts the leak is theoretical; the claim, not the deployment, is what
is wrong.

**While open, deliberately not pinned as an acceptance test:** a
passing test that compiled this program would have read as an
endorsement. The shift rule landed as `T034` with the exact-set
rejection tests listed under "Pinned by" above, and this entry closed.
The selfhost shadow (`selfhost/taint_check.sigil`) has no shift rule:
`T034` is oracle-only, like `T033`, and the SH-TAINT differential
filters both sides to its 13-code core set, so the shadow lags the
oracle on this rule rather than disagreeing with it.

---

## Effect-check ring routing — a generic was checked under the FIRST module's ring — CLOSED by the governing meet (2026-09-30)

**Status:** Closed. Monomorphized instances (and closures lifted while one is
re-checked) are effect- and ring-checked under the MEET of the defining module
and every module whose scope resolved names in the re-checked body
(`TypedProgram::governing_context`, BUG-5b; claim 50 in `docs/CLAIMS.md`,
SR-019 in `docs/RESIDUAL_RISKS.md`, pinned by `effect_ring_routing.rs`). The
fix landed in the same integration as this entry's measurements, so the
behavior below was never on `main` without its fix. The meet governed CHECKING
while EMISSION followed the filing module (`modules[0]`), so the two-ring
placement gate refused every mirror layout with R007 (SR-018, #768). Since LG
(`docs/specs/lexical-generics.md`, 2026-11-03) an instance body is checked in
its DEFINER's scope, so the governing modules are the definer alone, and an
instance is EMITTED in the first module of its definer's ring, so the gate has
nothing to refuse on these layouts: each compiles end to end, as its twin does
(#768 closed). **Owner:** effect/ring gate owners. **Review point:** any change
to the instance arm of the drain in `crates/sigil-compiler/src/type_check/mod.rs`
or to the definer recorded at instantiation. Everything below is the
measurement against `main` at `ae026aec`, kept as history; the
`effect_ring_scope.rs` pins it cites were flipped when the fix landed — each
escape to its twin's code, each mirror to exactly {R007} — and the mirrors
flipped again with LG-5, to exactly {} like their twins.

**Vector:** monomorphized generic instances are filed under `modules[0]`
regardless of their defining module, and both `effect_check` and `ring_check`
key on the filing module's ring. Measured against the compiler built from
`main` at `ae026aec`, with the program's first module carrying the ring
opposite to the generic's own:

- An inner-ring generic function whose body calls an `extern` COMPILES CLEAN
  when the first module is outer-ring. The measured diagnostic set for that
  program is exactly EMPTY — not "R003 is replaced by something else", not
  "another gate catches it later": nothing rejects it. Its byte-identical
  non-generic twin is exactly {R003}. R004 does not apply (there is no
  cross-ring call — the `extern` is declared in the inner module itself), E003
  does not apply (the generic names no privilege effect in its row), and the
  taint gates are silent once the result is bound `@Internal`. This escape
  matters most for the effect story: R003 is one of the two host-boundary fences
  the inner-ring effect-check exemption rests on. It is not the only ring-code
  escape — R001 and R002 escape in the opposite module order (see "Ring codes"
  below) — and `docs/SOUNDNESS_MATRIX.md` SND-RING-001 recorded the R001,
  R002 and R003 clauses as proven for non-generic code only until the meet landed.
- An inner-ring generic function with an undeclared effect DOES produce E001,
  and one containing `handle Unsafe` DOES produce E002, where the non-generic
  twins compile clean. Fail-closed, but the scope sentences in the diagnostic
  docs would otherwise read as promising the opposite. Do not read every
  inner-ring E001 as this gap: a second, ring-blind emitter in the type checker
  (`bind_and_check_effect_rows`) raises E001 for row contravariance on a generic
  callee's `Fn`-typed formal regardless of ring or module order, pinned in
  `crates/sigil-compiler/tests/effect_ring_scope.rs`. E002 has no such twin.
- With an inner-ring first module the mirror holds: an outer-ring generic
  function or generic impl method escapes the effect check entirely.

**Ring codes — every code `ring_check.rs` emits escapes.** The same filing
reaches R001, R002 and R003, because `ring_check` keys all three on the filing
module's ring. Each measured against its byte-identical non-generic twin, in both
first-module orders, against `main` at `ae026aec`, and pinned as exact code
sets in
`crates/sigil-compiler/tests/effect_ring_scope.rs` (section "Ring codes under monomorph routing": written as
EXPECTED TO FLIP against `ae026aec` and flipped in the landing that merged
`p2b/routing`, so each ESCAPES bullet below now pins the twin's code, and each
mirror — accepted by the meet, as its twin — pinned exactly {R007} while its
instance was filed in the other ring than its caller, and pins exactly {} since
LG-5 emits it in its definer's ring (#768)):

- R001 ESCAPES — inner-ring first module, outer-ring generic owning a cap as a
  parameter, as its return type, or `let`-bound (free fn or generic impl method):
  exactly EMPTY; twin exactly {R001}.
- R002 ESCAPES — inner-ring first module, outer-ring generic returning a
  cap-reference-bearing closure type (`-> Fn(i64) -> &Tool`): exactly EMPTY;
  twin exactly {R002}. (A bare `-> &Tool` does not reach R002: T253 pre-empts it
  in both twins.)
- R003 ESCAPES — outer-ring first module, inner-ring generic calling an `extern`
  (free fn or generic impl method): exactly EMPTY; twin exactly {R003}. This is
  the direction described in the first bullet above.
- Each mirror is fail-CLOSED: after an inner-ring first module an outer-ring
  `#[trusted]` generic calling an `extern` is exactly {R003}; after an outer-ring
  first module an inner-ring generic owning a cap is exactly {R001} and one
  returning a cap-reference closure type is exactly {R002}. Every twin is clean.
- NOT affected: R004 (raised by the type checker, both call directions) and R006
  (a module attribute) are identical for a generic and its twin in both orders,
  where each generic is defined and called in one module. R004 is judged against
  the ring of the module being checked. Until LG-2 a generic free fn's body was
  re-checked while the module being checked built its instance, so with the
  definer and that module in different rings R004 followed the instantiating
  module, and an outer-ring generic's call into the inner ring escaped R004 when
  an inner-ring module instantiated it — a split reachable only through the
  bare-name gap below. Since LG-2 the body is checked in its DEFINER's ring, so
  R004 inside a generic body follows the definer like its twin's, and the call
  INTO a generic is judged at its own call site (LG-1); pinned by
  `r004_in_a_generic_body_follows_the_definer` in
  `crates/sigil-compiler/tests/effect_ring_routing.rs`. A generic method was
  never split, since a method call resolves only within the caller's ring.
  R005 is never emitted;
  R010–R013 are AIR-level invariants with no ring key. An uninstantiated generic
  has no typed instance, so it has nothing to check or emit.

So `docs/SOUNDNESS_MATRIX.md` SND-RING-001 recorded the R001, R002 and R003
clauses as proven for non-generic code only; with the meet it records them for
generic code too (its "GENERIC CODE, HISTORY AND PINS" paragraph).

**Why it was filed here and not in `docs/RESIDUAL_RISKS.md`:** that register's
completion gate admits only `Closed` and `Accepted` rows, and an `Accepted` row
must carry a real tracking-issue reference. When measured, this gap had neither a
fix in this tree nor an issue number, and inventing one would have been worse than
filing it here with an owner and a review point. The fix now carries SR-019.

---

## E003 covers free functions only, and only a DECLARED row

**Status:** Open, two limits, both confirmed by repro against `main` at
`ae026aec`. **Owner:** effect/ring gate owners (`type_check/validators.rs`,
`validate_inner_ring_no_effects`). **Review point:** before E003 is cited as a
host-boundary fence anywhere, or on any change to the inner-ring privilege-row
validator. Not fixed here.

**Vector 1 — impl methods are outside the walk.** `validate_inner_ring_no_effects`
iterates `module.items` and matches `Item::FnDef` only
(`crates/sigil-compiler/src/type_check/validators.rs`, the walker around line
395). An inner-ring impl method may therefore declare `! { Unsafe }` and even
contain a `handle Unsafe` block: the program compiles clean, exit 0, empty
diagnostic set, while the free-function twin is exactly {E003}. Reaching the
host from there is still fenced by R003 (an extern call from such a method is
rejected), so this is a hole in the row-hygiene rule, not a demonstrated host
escape.

**Vector 2 — a row-less function needs no row.** E003 rejects the privilege
effect NAMED in a declared row. An inner-ring function that declares no row at
all may still write `handle Unsafe { ... }`, which the effect checker skips in
the inner ring, so E002 does not fire either. Pinned as a clean compile by
`inner_ring_handle_unsafe_is_exempt_outer_fires_e002` in
`crates/sigil-compiler/tests/effect_ring_scope.rs`.

Consequence for the docs: E003 must not be listed as one of the fences that
make the inner-ring effect-check exemption safe. R003 and R004 are the fences
that carry that weight.

---

## Generic functions resolve by bare name across modules — CLOSED (2026-11-03)

**Status:** Closed by LG-1 and LG-2 (`docs/specs/lexical-generics.md`). A
generic free fn resolves through the same module-scoped resolver as a
non-generic one — the caller's own module, its `use` imports, a qualified path —
with T062, T155, N008 and R004 exactly as the twin gets them (first vector:
`generic_free_fn_call_obeys_use_and_r004` in
`crates/sigil-compiler/tests/effect_ring_routing.rs`, the `lg1_*` tests in
`crates/sigil-compiler/tests/lexical_generics.rs`, fixtures
`tests/reject/generic_bare_call_needs_use.sigil`,
`tests/reject/generic_private_qualified_call.sigil`); and an instance body is
checked in its DEFINER's scope, so it cannot see its instantiator's private
functions (second vector: `generic_body_resolves_in_its_definers_scope`,
`lg2_generic_body_cannot_reach_its_instantiators_private_fns`,
`tests/reject/generic_body_cannot_reach_instantiator_private.sigil`). The two
`known_gap_*` pins that measured the gap as it stood were replaced by those; the
R004 split those layouts rode is pinned closed by
`r004_in_a_generic_body_follows_the_definer`. Found 2026-09-28 while fixing the
two-ring call-index defect (P2B-TWORING round 2, diagnostic R007); pre-existing,
not introduced by that fix, and not closed by the BUG-5b routing work (the
governing meet bounded what the instance may do, not whether the call is
visible). Owner: `sigil-compiler` type checker (call resolution). Review point:
any change to `call_resolve.rs`'s single resolver or to the scope an instance
body is checked in (`MonomorphTracker::enter_instance_scope`). Everything below
is the measurement against the tree before LG, kept as history.

**Vector (measured on single-file multi-module sources with the round-2
CLI):** a generic function is callable by its BARE name from any module of
the compilation unit, even when it is private and even across the ring
boundary. The same call to a non-generic function is rejected (`undefined
function`), and the qualified spelling of the generic (`first::ident`) is
rejected too, so only the bare-name generic path leaks:

```sigil
#[ring(outer)]
module a;
fn dummy() -> i64 { return 0; }
module b;                                  // inner ring
fn ident<T>(x: T) -> T { return x; }       // PRIVATE to b
#[ring(outer)]
module c;
pub fn tool_main(input_ptr: i32, input_len: i32) -> i64 { return 0 - ident(42); }
```

compiles clean (`sigil check --json` reports `"status": "ok"` and a module is
emitted): outer `c` directly calls private inner `b::ident` with no
privacy diagnostic and no cross-ring (R004) diagnostic. The single-ring
variant (private generic in one module, bare call from another) compiles
too, bypassing module privacy.

**What R007 covers:** when the monomorphized instance lands in a ring other
than its caller's (it is filed under the FIRST module), the lowered call
crosses the ring boundary and R007 rejects it at emission. Above, the first
module `a` is outer like the caller, so the instance and the call are both
outer and nothing fires. With the governing meet in place this is unchanged:
no CHECKER rejects a bare-name generic call, so a source-level cross-ring call
is refused (R007) exactly when its instance is filed in the other ring than its
caller, and compiles otherwise. Pinned both ways in
`known_gap_generic_free_fn_call_bypasses_use_and_r004`: an inner module calling
an outer generic, outer definer first, passes the checker layer and is exactly
{R007} end to end (with or without `use`); the same call with the inner caller
first compiles. R007 is a by-product of filing there, not a fence for this gap,
and it would stop firing for the first layout once #768 emits instances into
their governing ring. The module-privacy and `use` bypass is open in every
layout.

**Fix direction:** resolve generic callees through the same module-scoped
path as non-generic ones, so privacy and R004 apply at the source call
site. It needs its own change and fixture corpus.

**Vector, restated with the governing meet in place:** a generic free fn is resolved by BARE NAME from a program-wide table
(`universe.generic_fns`, `type_check/expressions/calls.rs`), independently of the calling
module's `use` scope and of the R004 cross-ring rule. An inner-ring module can therefore call an
outer-ring module's generic directly, with no `use`, where the byte-identical
non-generic twin is exactly T062 (no `use`) or exactly R004 (with `use`). Pinned as it stands by
`known_gap_generic_free_fn_call_bypasses_use_and_r004` in
`crates/sigil-compiler/tests/effect_ring_routing.rs`, which is written to FAIL when the gap is
closed.

**What bounds it today:** the instance such a call creates is governed by the MEET of its
definer and the caller's scope (`TypedProgram::governing_context`, SR-019): it is effect-walked
unless every governing module is inner-ring, holds `handle Unsafe` authority only if every one is
trusted, and gets BOTH rings' rules when it straddles them — so an inner caller routing an
`extern` through an outer generic is exactly R003
(`outer_generic_resolving_an_inner_callers_extern_is_r003`). What is NOT bounded is visibility:
the call itself passes every checker (R007 refuses it at emission only when the instance is
filed in the other ring than the caller, see above), and a private-by-convention generic is
callable program-wide.

**Fix direction (a language decision, deliberately not taken in BUG-5b):** resolve generic free
fns through the same `use`-scope and ring filter as non-generic ones (`call_resolve.rs`). It
rejects programs that compile today — any cross-module generic call without `use`, and every
cross-ring one — so it needs a corpus measurement first. Owner: `sigil-compiler/type_check`.
Review point: with the SR-019 follow-up (re-checking free-fn instances in the definer's scope),
which touches the same resolution path.

**Second vector, the other direction (found 2026-10-05 by the independent review of #797;
measured on main `e0f991c2`): a generic body reaches its INSTANTIATOR's private functions.** A
generic free fn's body is re-checked in the context of the module whose call creates the
instance, that module's function sigs, `use` scope and ring (SR-019), and its function sigs
include its PRIVATE functions. So a generic defined in `lib` can call a private function of any
module that instantiates it, by bare name:

```sigil
#[ring(outer)] #[trusted]
module host;
extern "C" fn fs_read(path: i32, path_len: i32) -> i64 ! { FFI, Unsafe };
fn raw(p: i32, n: i32) -> i64 ! { FFI, Unsafe } { let r: i64 @Internal = fs_read(p, n); return 0; }
fn secret_helper(y: i64) -> i64 { return y * 2; }
pub fn boot(p: i32, n: i32) -> i64 ! { FFI, Unsafe } { return g(1, p, n); }
pub fn boot2(y: i64) -> i64 { return h(1, y); }
#[ring(outer)]
module lib;
pub fn g<T>(x: T, p: i32, n: i32) -> i64 ! { FFI, Unsafe } { return raw(p, n); }
pub fn h<T>(x: T, y: i64) -> i64 { return secret_helper(y); }
```

compiles clean in both module orders (`sigil check --json` reports `"status": "ok"`): untrusted
`lib`'s generics call `host`'s private FFI wrapper and its private pure function. The
non-generic twins (`lib` with `use sigil::host`, and `host` without its calls, since a `use` in
both directions is a cyclic module dependency) are exactly T062 for the bare calls and exactly
T155 for `host::raw` and `host::secret_helper`. Trust does not matter (an untrusted `host` leaks the
same), and the leak crosses rings: an inner-ring generic reaches an outer-ring module's private
pure function when the outer module sorts first (the instance is filed in its ring); with the
inner definer first the instance is filed in the inner ring and the outer caller's call is R007,
the filing by-product described above. A generic IMPL METHOD does not leak: CF-D9 gives it its
definer's function sigs, and the `use`-scope fallback admits only `pub` names (exactly T062).
Pinned as it stands by `known_gap_generic_body_reaches_the_instantiating_modules_private_fns` in
`crates/sigil-compiler/tests/effect_ring_routing.rs`, written to FAIL when the gap is closed.

**What bounds the second vector today:** everything but visibility. The instance's effect row
(a private FFI wrapper's `{ FFI, Unsafe }` must be declared on the generic, or E001; a private
pure function needs no row, so nothing bounds that form), the governing meet (R003 for an
`extern`, E002 for `handle Unsafe`), E003 for a privilege row on an inner-ring definer, and
capability values, which must be passed. The fix is SR-019's follow-up: re-check a free-fn
instance body in its DEFINER's scope, so a generic body resolves exactly as its non-generic twin.

---

## A negative `i32` index read and wrote past its buffer — CLOSED

**Status:** Closed in `sigil-compiler/air` by `index_for_bounds_check`, which hands every bounds
check its index as a `u32`.

**Vector:** the emitter picks a compare's signedness from its left operand. An 8-byte index was
wrapped to `u32` before its bounds check, but a 4-byte signed one reached the check as an `i32`,
and the signed `i32.ge_s` / `i32.gt_s` let a negative index through. Found on `byte_at`, and
present at every bounds check that took the index as it came:

- `s.byte_at(i)` read the byte `-i` positions before the string. With `"XYZ"` laid out before
  `"hello"`, `byte_at(-1)` on `"hello"` read the `Z`:

  ```sigil
  let x: str = "XYZ";
  let s: str = "hello";
  let i: i32 = 0 - 1;
  return s.byte_at(i) + x.len();
  ```

  This returned 93 (90 plus 3) instead of trapping.
- `a[i]` read, and `a[i] = v` WROTE, before the array.
- `s[i]` read before a slice.
- `&a[lo..hi]` built a slice that began before its array. Both of its checks, `lo > hi` and
  `hi > len`, were signed.

Each ran to completion without a trap. The same programs with an 8-byte index trapped.

**Fix:** `index_for_bounds_check` reinterprets a 4-byte signed index as `u32` (a typed copy, bits
unchanged: the `.as_u32()` lowering) wherever an 8-byte one is wrapped. A negative index is then
at least 2^31 and fails the unsigned check. A `u32` or 8-byte index lowers to the same bytes as
before. The self-hosted compiler makes the same copy in `byte_at` and at an array element
(`selfhost/air.sigil`), and it refuses slice construction and slice indexing.

**Pinned by:**
- `byte_at_traps_out_of_bounds_at_every_index_width` in `crates/sigil-runtime/tests/str_api.rs`;
- `crates/sigil-runtime/tests/signed_index_bounds.rs`: array reads and writes, slice reads and
  slice ranges.

Both run every index width the type checker admits, each with an in-bounds control. An
out-of-bounds program returns 0 unless it traps, so a missed trap reads as `Ok`. Run against the
compiler before the fix, every one of them fails on its negative `i32` index.
`tests/compile/signed_index_bounds.sigil` pins the new lowering's bytes in the parity manifest.

---

## Construct parts typed at their default width — CLOSED, except unannotated mixed-width arrays

**Status:** Closed in `sigil-compiler/type_check` (SR-032) for enum payloads and record fields (of
a generic enum or record too, with or without an annotation that names the instance), tuple
elements, array elements under an array slot, assigned values, returns, the arguments of a
resolved, generic or closure call (a closure inside one included), and a value typed by an
integer literal it is not, at every site that narrows one. One shape stays open, pinned by
`known_gap_mixed_width_array_elements` in `crates/sigil-runtime/tests/construct_slot_width.rs`,
which is written to fail when it closes. It predates SR-032. Owner: `sigil-compiler` type
checker. Review point: any change to integer-literal narrowing (`resolve_int_literals_in_expr`,
`first_unnarrowable_value`, `fit_to_instance_slot`), to array element inference, or to generic
call or construction inference.

**Vector:** a construct lays each part out at the width of the part's own type, while every reader
uses the slot's declared type. An unannotated array literal takes its first element's type, and a
later element built at other widths passes the homogeneity check (`[(1, 10), (x, 20)]` with
`x: i32`). The array is read as `(i64, i64)` elements, so `a[1]` reads wrong bytes.

**Closed with it**, each pinned by a test in the same file:

- a value typed by an integer literal it is not (a local bound by `let n = 5;` or `let p = (5, 6);`,
  a call such as `id(5)`, an enum construct built before its slot was known), narrowed to a 4-byte
  or `u256` slot, is rejected with the site's own code (T071, T041, T045, T049, T054, T055). The
  scalar form compiled to a module the engine refused (the `i32` half of the literal-binding entry
  below), except in a tuple element or a record field, where it ran with a wrong value. The compound
  form ran with its parts at other offsets: `let p = (5, 6);` passed to a `(i32, i32)` parameter
  read `(5, 0)`. The rule is per value, so it also rejects a value that happened to read back right
  because its only narrow part is its last (`let o = Some(5);` passed to an `Option<i32>` parameter,
  `let p = (1, 2);` into a `(i64, i32)`), failing closed. A function value whose parameter or return
  a literal typed is such a value too: its instance computes at the `i64` default. Passed to a
  resolved call's `Fn() -> i32` parameter, bound by `let k: Fn() -> i32 = g;` or returned as an
  `Fn() -> i32` (`g` from `constf(7, c)`), it was read as an `i32` and trapped at the indirect call,
  on main too. It is T071, T041 or T049 now, and it passes at `i64` and `u64`. The rule is per
  value, so a binding that is never called is rejected too, where main ran it, failing closed. A
  `Result` is held to it too since 2026-11-12, of either spelling (remediation defect ST-1, the
  `Ok`/`Err` entry below): one bound by `let r = Ok((1, 40));` and returned from a `-> Result<(i32, i64), i64>`, or
  a generic instance's `Ok(x)` under a narrower `let`, read its second part as `40 << 32`, and is
  the site's own code now (T049, T041, T071). A scalar one read back right and is rejected too,
  failing closed, as an `Option`'s is;
- a generic function's argument is pinned once a turbofish or the arguments before it bind its
  type parameters, and fitted to its parameter type once the instance is known otherwise
  (`fit_to_instance_slot`): its literal parts are narrowed (a literal that does not fit its part
  is T071), and it is checked against the type at every depth. No generic call checked its
  arguments before, so a `(i64, i64)` argument for a `(i32, i64)` parameter compiled. Two
  differences are stored alike and pass, as they did before: a `u64` where a literal bound the
  parameter, which the literal's `i64` instance reads (and computes on signed, the OPEN entry
  below), and a bare `None` typed without arguments, which main passed too. A unit variant is a
  tag-only cell, but a method could give a value with a payload such a type until car C6 held a
  method's argument to its parameter's type (the entry on the arity check below, its method half
  closed). Any other difference in signedness is T071: `max(a, b)` with
  `a: u32` and `b: i32` compiled. A slot a literal bound is compared at the `i64` default
  through every type, so a `[i32; 3]` for `xs: &[T]` is T071 (the instance read its first
  element as the slice's length), and so is a function value whose return a literal typed,
  for an `i32` return (it trapped at the indirect call). Such a part of a function type is the
  `i64` its instance computes, so it reads alike at `u64` too: the same value passes for a `u64`
  return, and so does a `u64` closure beside a literal that bound a record's `T`. An earlier
  step of this change rejected both (T071), where main ran them. An out-of-range literal is
  reported once, at its span (`report_once`): the pin and the fit each reported it, and so did a
  tuple's element narrowed again at its argument or its `let`. A literal in a generic body that
  two instances narrow is reported once too, where main reported it once per instance. Two
  double reports from other
  checks remain: `let h: Hold<i32> = Hold { v: 5000000000 };` (the field check and the
  pinned-annotation check, on main too), and the record order below;
- an argument whose parameter type mentions a function type is inferred with no slot, since a
  closure in it binds a row variable, so the literals beside a closure kept the `i64` default:
  `g((c, (1, 40)), 0)` for `p: (Fn(i64) -> i64, (i32, i64))` read 171798691940. They are narrowed
  once the instance is known. An enum construct there is built before that, and is T071 where
  the instance reads it otherwise: `g(5, (Some(5), f))` for `t: (Option<i32>, Fn(i64) -> i64)`
  (main read it back right only because the narrow part is the cell's last). A generic enum
  binds no row variable (E011), so its function-typed payload is pinned like any other. An
  earlier step of this change left such a payload unpinned and unfitted with no instance in
  view, and `W::F((1, 40, f), 7)` for `F((i32, i64, Fn(i64) -> i64), T)` read 171798691940, as
  on main;
- a generic record's field or a generic enum's payload whose declared type mentions a type
  parameter, built with no annotation that names the instance, kept the widths it was typed
  with: `P { t: (1, 40) }` for `record P<T> { t: (i32, T) }`, and `let b = B::V((1, 40));` for
  `V((i32, T))`, read 171798691940. Each is now pinned once the parts written before it bind its
  type parameters, as a generic call's argument is (so `R { a: x, o: Some(5) }` and
  `E::V(x, Some(5))` build the `Some` at `Option<i32>`), and fitted to the instance otherwise; a
  part the instance does not read alike is T071 (a `bool` in the `i32` part compiled without a
  diagnostic). A part written before the part that binds its type parameter is built first, so
  an enum construct there is T071 (`R { o: Some(5), a: x }`), as the same order is for a generic
  call; main read it back right only because the narrow part was the cell's last. A record's
  pin takes the bindings of the fields written before it, as a generic call's does, where a
  concrete type nested in a later field replaces a literal's binding. Its instance is built from
  the fields in declared order instead, where the first binding wins and nothing replaces it. So
  a literal in the first declared field that binds `T` builds the `i64` instance: a `u32` beside
  it (`Pair { a: 5, b: u }`) is T071, since the 4-byte value sat in an 8-byte field and `p.b`
  read 4 bytes past it, the next allocation's, and so is `R { a: 5, o: s }` with
  `s: Option<i32>` (main read `r.o` as 21474836485), where `f(5, s)` builds `f<i32>`. Written
  the other way round, `R { o: s, a: 5 }` pins the literal to `s`'s `i32` and reads back 5: the
  verdict follows the written order, and both verdicts are sound. Where the two rules disagree,
  the instance is the declared order's, and a field the pin typed otherwise is T071 too:
  `R { a: 5, o: s, c: 7 }` is T071 for `o` and again for `c`. A nested construct the pin typed
  reports a conflict with an earlier field's binding as an annotation's (T071, for
  `R { a: x, inner: Hold { v: y } }` with `x: i32` and `y: i64`), where main reported the two
  bindings' conflict (T234). Both fail closed. A generic enum's
  payload is the same: `PE::P(5, x)` with `x: i32` is T071 (main read it back as 57 only because
  the cell is allocated at the instance's size and the slot's high bytes were zero);
- a closure passed to a generic function was checked for its effect row only, and only at a
  top-level function-typed parameter, so one taking a `(i64, i64)` for `Fn((i32, i64)) -> T` read
  its argument at other offsets, at the top level or inside a tuple, an `Option`, a generic
  record's field or a generic enum's payload (171798691841 once the argument was laid out at its
  slot's widths; main returned 1, by accident). Its parameter and return types are now checked
  wherever it sits, a parameter against the value the instance passes in, so a bare `None`
  passed in for an `Option<i64>` parameter fits. Its effect row is not: the OPEN entry below;
- a closure's parameter and return annotations were resolved without the arity check that a
  non-generic signature's, a `let`'s, a field's and a payload's types have, so
  `fn(o: Option) -> i64` typed a value that may carry a payload as an enum without type
  arguments, which a generic call accepts in any instance's place: `or_default(o, 7)` inside
  such a closure read a 4-byte payload as 8 bytes (4294967301). They are now T231. A generic
  signature still skips the check (the OPEN entry on the arity check below);
- a closure-typed local's arguments are pinned to its parameter types;
- a generic call whose type parameter a literal binds first keeps that literal's `i64` instance
  (the first top-level binding wins, X-M7), so a later argument or a result stored otherwise
  (`id2(5, n)` with `n: u32`, `let x: u32 = id(5);`) is rejected (T071, T041). Each compiled to a
  module the engine refused. Taking the instance from the slot instead would accept them; that
  is an inference change of its own, and until it lands they fail closed.

---

## A `u64` read by the `i64` instance a literal chose computes signed — OPEN

**Status:** Open. Found 2026-10-04 in SR-032's fifth review; pre-existing, measured the same on
`main` (`77b85c2`). Pinned by `known_gap_u64_where_a_literal_bound_the_instance_computes_signed`
in `crates/sigil-runtime/tests/construct_slot_width.rs`, which is written to fail when the gap is
closed. Owner: `sigil-compiler` type checker (generic call inference, `unify_inner`). Review
point: with the inference change that takes a generic instance from its strongest binding, and
before any claim that a generic call computes at its arguments' signedness.

**Vector:** in a generic call a literal binds a type parameter first and weakly, and a later
top-level argument does not replace it (X-M7, kept for parity with the self-hosted checker), so
`max(0, n)` with `n: u64` builds `max<i64>`. A `u64` is stored as an `i64` is, so the call passes
it as main did, but the instance compares and divides it signed: with `n` at `u64::MAX`,
`max(0, n)` returns 0. The mirror case passes too: a function whose return a literal typed
computes an `i64`, and a `u64` slot reads those bits unsigned. `big(d, g)` with `d: u64` and `g`
from `constf(7, c)`, where `c` returns -1, compares -1 as `u64::MAX` and returns 1, as on main,
and as `let u: u64 = n;` does for `let n = 0 - 1;`.

---

## A closure's effect row is lost through a generic parameter that is not a top-level `Fn` — OPEN

**Status:** Open (attack surface). Found 2026-10-04 in SR-032's fifth review, and widened in its
sixth; pre-existing, measured the same on `main` (`77b85c2`). Pinned in the outer ring, which
checks effects, by `known_gap_closure_effect_row_through_a_generic_parameter` in
`crates/sigil-runtime/tests/construct_slot_width.rs`, which is written to fail when the gap is
closed, beside its top-level twin and a direct call (both E001). Owner: effect checker (`bind_and_check_effect_rows` in
`type_check/expressions/calls.rs`). Review point: before any claim that a pure function performs
no effect, and with any change to row binding for generic calls.

**Vector:** `bind_and_check_effect_rows` binds and checks a closure's effect row only against a
formal written `Fn(..)` at the top level of a generic function's signature, and the instance's
indirect call discharges the formal's row, not the closure's. A closure that reaches the
instance any other way keeps no row: passed as `b: T` beside a pure closure (`pick(p, q)` returns
a value of the pure closure's type), inside a tuple (`p: (Fn(i64) -> T, i64)`), or stored in a
generic record's `Fn(i64) -> T` field. A pure `tool_main` in the outer ring then calls a closure
that performs `Log`, and returns 9. SR-032's argument check compares a closure's parameter and
return types at every depth, but not its effect row or its linearity. Linearity is lost through
the same slots and more: the next entry.

---

## A linear closure passed through a generic slot is called more than once — OPEN

**Status:** Open (attack surface). Found 2026-10-05 in SR-032's eighth review; pre-existing,
measured the same on `main` (`7693116`). Pinned by
`known_gap_linear_closure_through_a_generic_slot_is_called_twice` in
`crates/sigil-runtime/tests/construct_slot_width.rs`, which is written to fail when the gap is
closed. Owner: `sigil-compiler` type checker (`type_compatible`'s `Fn` linearity rule, which
rejects the two twins below, and SR-032's argument check, `stored_alike`). Review point: before
any claim that a typestate value is consumed at most once through a function value.

**Vector:** a closure that captures a typestate value is linear: `q` below moves `a: File<Open>`
into `shut`, so it may run once. A resolved call's non-linear `Fn() -> i64` parameter rejects it
(T071), and so does a generic enum's concrete `Fn() -> i64` payload. But a generic function's
`Fn() -> i64` parameter (`twice(1, q)` for `twice<T>(d: T, f: Fn() -> i64)`), a generic enum's
`Fn() -> T` payload and a generic record's `Fn() -> T` field each take it. The program then calls
it twice, so `shut` consumes the same `File<Open>` twice, and each program returns 6 (3 + 3).
Fallback 1 checks no argument's linearity, and SR-032's fit to an instance compares a closure's
parameter and return types, not its linearity or its effect row.

---

## A generic signature skips the arity check — OPEN (its method-argument half CLOSED by car C6)

**Status:** Open (attack surface), narrowed 2026-11-16 by car C6 (remediation defect MA-1), which
closed the entry's other half: since then a method's argument is held to its parameter's type by
a free function's rule, pinned by `a_methods_argument_is_held_to_its_parameter_type` in
`crates/sigil-runtime/tests/construct_slot_width.rs` and, in both type checkers, by
`pr_g3b_adversarial_neg_codes_match_oracle` and `ma1_witnesses_pin_both_type_checkers` in
`crates/sigil-runtime/tests/typecheck_differential.rs` (the seed's composed gate drops T071 by HB-2:
below).
Found 2026-10-04 in SR-032's sixth review; pre-existing, measured the same on `main` (`77b85c2`).
What stays open is pinned by `known_gap_generic_signature_skips_the_arity_check` in
`construct_slot_width.rs`, which is written to fail when it is closed. Owner: `sigil-compiler`
type checker (signature validation in `type_check/mod.rs`). Review point: before any claim that
every signature is held to the arity rule, or that an enum type written without type arguments
is a tag-only cell.

**Vector:** a generic function's or generic impl's signature is not held to the arity rule (T231),
so `fn keep<T>(o: Option, d: T)` compiles where its non-generic twin is T231, and declares a
parameter of an enum type written without type arguments, which a generic call's fit (SR-032's)
accepts in any instance's place. The routes that gave such a parameter a payload went through a
method's argument, unchecked until car C6: an `Option<i32>` passed to a generic impl method's
`o: Option`, or to `x: T` of a `Holder<Option>` built from `Holder { v: None }`, reached
`or_default(o, 7)`, which read its 4-byte payload as 8 bytes (4294967301). Both are T071 now, and
so is the entry's `(i64, i64)` passed for a method's `(i32, i64)` parameter (171798691940 before).
An `Option<i32>` passed to a generic free function's `o: Option` is T071, and was before; an
assignment of one into such a field is T043 and T045 (measured 2026-11-16). No route measured
here gives such a parameter a payload any more; the signature itself is what stays open.

**The method half, closed by car C6 (MA-1):** a method call held an argument only to an integer
literal's fit, a machine-integer parameter, a top-level function-typed parameter and a fill of an
unknown part, and passed any other as it was: at an inherent method, a generic impl's, a trait
method, a bounded generic's, `Vec::push`, `Map::insert`, a chained call and a method reached
through a record field, a `(i64, i64)` for an `(i32, i64)` read 171798692840. `Vec::push` did so
whether the `Vec` was annotated (`let mut v: Vec<(i32, i64)> = Vec::new();`) or typed by a
turbofish (`Vec::new::<(i32, i64)>()`, a spelling car C5's second round opened: the turbofish was
ignored before it, and that call was T150). Each is held now by
the free function's rule, through the functions C5 shared (`check_resolved_argument`, and at a
generic impl's or a method's own instance `narrow_argument_to_instance_slot`); the function-typed
parameter's arm stays, for the effect row it also checks (`generic_method_concrete_row_is_enforced`),
and so does the unknown part's, for its receiver's hint; the literal and machine-integer arms are
the rule's own cases. A method on `str` was checked already.

**The two type checkers and the seed.** The self-hosted type checker makes the matching change, by a
seed succession, with its free call's two checks (`tc_check_composite`, `tc_check_assign`), so it
holds only what they hold: not a composite against a composite (cf07, cf07c, cf15 and cf16 pass it,
as their free twin cf01 always has), not an integer literal's range, and neither side while it is a
type parameter. The self-hosted compiler's composed gate drops T071 (HB-2, `docs/CLAIMS.md`, and
`selfhost/pipeline.sigil`'s gate comment), so the seed answers the witnesses as it did before the
car: no module for cf01, cf07, cf07b, cf07c, cf15 and cf16 (its `!!` poison), and for t1, a
`Q { a: i64, b: i64 }` passed for a method's `P { a: i32, b: i32 }` that both type checkers refuse,
a module that returns 1040 by reading the high half of `q.a` as `p.b` (a wrong-layout read, built
to look right). Pinned by `ma1_witnesses_pin_both_type_checkers` in `typecheck_differential.rs` and
`ma1_witnesses_pin_the_oracle_and_the_seed` in `pipeline_differential.rs`.

**A registered divergence (C6's review, S2).** The self-hosted type checker types a method-form call
by its signature's return, which it leaves as Unit for a tuple or an array, with no detail. Such a
result passed for a method's tuple or array parameter is T071 there since this car, where production
accepts it (`r.take(r.mk())`: a1, a7, a10, a11 and g24 in the review, silent on `main`), as a free
call given one always was (a2). It is not fixed. Skipping that comparison for such an argument,
measured over 6,935 programs, clears the five and also lets through h05, a method call returning
`(i64, i64)` passed for a method's `(i32, i64)`, which both type checkers refuse now and which the
mirror can tell from a1 only by the return type it does not keep; carrying that type in a method's
signature and its call's record re-types every use of such a call (a14's `let`, T041 in the
self-hosted checker on `main` too, and the free twin a2). The seed answers all of them alike (its
gate drops T071). Pinned by `a_method_call_result_as_an_argument_is_a_registered_divergence` in
`typecheck_differential.rs`, written to fail on the day the two type checkers agree on a row.

**Its cost, and its cause fixed (LA-1, car C8's last commit).** Holding a method's argument to its
parameter's type refused a method call in a generic body whose receiver's type named the type
parameter through a local, an annotation (`Vec<T>`, `Option<T>`, `Map<i64, V>`) or a turbofish
(`Vec::new::<T>()`): six programs in C6's review (k1, k3, k6, k8, k9 and k10), each 1040 on `main`,
which C6's last commit pinned exactly T071. The cause was pre-existing (remediation defect LA-1): a
type the body wrote that named a type parameter (a `let` or destructuring `let` annotation, a
closure's parameter or return, a turbofish) was resolved with no substitution, to an unknown named
type, though the instance's parameters and return were substituted. Since car C8's last commit
each such written type takes the instance's fully determined bindings (`resolve_written_type`,
`written_type_subst`), so those six return 1040 again, and so do programs that were refused on
`main` as well: the free twin (`push2(v, x)`), a return of the local, a read-back at the instance, a
bare `T` annotation at a scalar, tuple or generic instance (not at a non-generic record or enum
instance: N1, its own entry below), a destructuring `let`'s annotation, a closure's annotations
(C4's r10b returns its 9) and a turbofish that names an enclosing type parameter (the AF-1 entry
below). Each is pinned beside its concrete twin, which returns the same value, and a value of
another type handed to such a local is refused at the instance it does not fit (T071, or T041 for a
binding). A type parameter the instance left undetermined, in whole (`Option::None` gave it
nothing) or in part (a binding such as `Result<i64, _>`, or one still holding a literal's type), is
left out, so a written type naming it stays unresolved and is refused as before (T046, T071):
substituting it let `let y: T = d` accept any `d` at such an instance, and UT-1's w07 read 0 and
C4's v04 171798692840 where each means 1040. Of two type parameters, a determined one is
substituted and an undetermined one is not. All of it is pinned by
`a_type_a_generic_body_writes_is_substituted_per_instance` in `construct_slot_width.rs`. The fix
waited on car C7 and on car C8's first three commits: a written type that resolves let programs
reach holes the unresolved type had kept them from, instances fused at one key and a stack overflow
(IK-1 and SO-1, below, both closed first: IK-1 by distinct keys and the backstop, car C7, and by the
three routes car C8's first three commits close, the entry "One spelling, two functions or two
layouts"; SO-1 by the checker's own stack, car C7).

**Two costs of the fix, refused where `main` ran (C6's last review, its S1).** Programs `main` ran
only because a type their body wrote did not resolve are refused now that it resolves, none of
them tracked. Each is pinned at its exact codes beside what a program should write instead, which
returns the value the program meant, by `written_types_that_resolve_refuse_two_shapes_main_ran` in
`construct_slot_width.rs`. (1) A polymorphic recursion: a generic that calls itself at a bigger
type (`return down::<Vec<T> >(n - 1);`, an associated function's `Bq::down::<Bq<A> >`, or a local
`Option<Option<T> >` passed on) asks for one instance per level without end, and reaches the depth
limit (T151, or T150 for an associated function); on `main` the written `Vec<T>` was an unknown
name, one instance, and the recursion ran and returned 1040. Write the recursion at the instance
it is in (`down::<T>(n - 1)`, `Bq::down::<A>(n - 1)`, or pass the same value on). (2) A type
parameter named like a type its body writes bare now stands for the parameter in that body,
shadowing the type: `fn f<T>` beside a `record T` whose literal the body builds is {T071, T122};
on `main` the written name meant the type and it returned 1040. Name the type parameter apart from
the types the body writes (`fn f<U>`). Written with type arguments the name means the type, as on
`main`, since a type parameter takes none (the next paragraph): `fn f<Vec>` with a local
`Vec<i64>` (n10) was {T150, T041, T130, T132} here until C8's first review, and returns 1040 since,
as its twin named apart does. So does the bare name inside a written type that also gives it type
arguments: the parameter is left out of that whole type's substitution, and under `fn f<Bx>`
beside `record Bx<T>`, `let p: (Bx, Bx<i64>) = (x, Bx { v: 1040 });` reads both `Bx` as the
record, which `x` does not fit, so it is refused (T041) at every instance, on `main` and at the
car's head (C8's last review, its N1). One spelling is an exception to the rule, as on `main`: a
`let` whose annotation is spelled as its initializer's type renders takes that type without
resolving the annotation (the textual shortcut in `resolve_annotated_let_type`,
`type_check/statements.rs`), so under `fn f<T>` beside `record T`, `let y: T = T { a: 1, b: 40 };`
(m07) means the record and returns 1040, where p10's `Vec<T>` is resolved, shadowed, and refused
({T071, T122}) (C8's last review, its N2).

**A type parameter written with type arguments (C8's first review, its S1).** As the fix first
stood, a type parameter the body wrote with type arguments took the instance's binding and the
arguments were dropped, so `let y: U<i64, bool> = x;`, a closure's `fn(y: U<str>) -> U<bool>` with
`inner::<U<i64> >`, and `Bx<i64>` under a parameter named `Bx` were accepted at any instance (m08b,
m08c and m07b returned 1040; `main` refused each: T046, T049 and T071, T071). Such a parameter is
left out of the substitution for that written type (`resolve_written_type`), which resolves as on
`main`, to what the name means without the instance: unknown and refused, or the type of that name
(T046; T049 and T071, each twice; T071). Pinned, each beside the spelling that compiles and
returns 1040, by
`a_type_parameter_written_with_type_arguments_is_not_substituted` in `construct_slot_width.rs`.
Measured 2026-11-26 against the fix as it first stood, over 8,515 programs: those three refused,
m07c still refused (T071 then, T041 now, as on `main`), n10 accepted (1040), nothing else moves.
The same spelling in a signature (`fn f<U>(x: U<i64>)`, m08) drops its arguments on `main` too,
and at the car's head: a signature is substituted apart from the types a body writes, and this fix
does not reach it. It is pre-existing, and the review's program reads no wrong value (1040 on
`main` and at the head); it is not changed here. The code keeps a binding to a type constructor, a
higher-kinded `F<A>` (the one kind that takes arguments), but that arm does not apply today: the
substitution a written type takes keeps only an instance's concrete bindings
(`written_type_subst`), and a `TypeCtor` is not concrete (`type_is_concrete`), so no such binding
is there to keep. A body that writes `F<B>` under a higher-kinded `F` is refused as on `main`, at
`main` and at the car's head (C8's last review, its S2): `let r: F<B> = xs.fmap(f);` T046,
`idv::<F<B> >(xs.fmap(f))` {T049, T071, T253}, a closure `fn(y: F<B>) -> F<B>` {T049, T071},
`let p: (F<B>, i64)` {T041, T049}, and `F<B, A>` T046; m03, cited here before, writes no
`F<..>`. Registered in the entry "A body that writes `F<B>` under a higher-kinded `F` is refused"
(below); the arm stays as written.

---

## A variant call's turbofish is never read — OPEN

**Status:** Open (Medium), pre-existing on `main`, neither opened nor widened by car C8. Found
2026-11-27 by C8's last review (its S1; the hub's row VT-1). Pinned by
`known_gap_a_variant_calls_turbofish_is_never_read` in
`crates/sigil-runtime/tests/construct_slot_width.rs`, written to fail on the day the turbofish is
read. Owner: `sigil-compiler` type checker (`type_check/expressions/calls.rs`, the variant
constructor's arm, "Fallback 2"). Review point: before any claim that a variant constructor's
turbofish binds the enum's type arguments.

**Vector:** a variant constructor's payload is typed by itself and the enum's type arguments are
inferred from it, whatever the turbofish names:

```sigil
enum E<T> { V(T), N }
// in tool_main:
let e = E::V::<bool>(1040);   // accepted: the payload is an i64
match e { E::V(v) => { return 0 - v; }, E::N => { return 0; }, }   // returns 1040
```

The bare `V::<bool>(1040)` is accepted the same way, and so, in a generic body
`fn f<U>(x: U) -> U`, is `E::V::<U<bool, str> >(x)`, which returns 1040 at its `i64` instance.
The twins are refused: the type written on the binding instead (`let e: E<bool> = E::V(1040);`,
{T041, T054}) and a free generic function's turbofish (`id::<bool>(a)` with `a: i64`, {T054,
T071}). No wrong value is read: the payload is laid out and read at its own type. Claim 57 of
`docs/CLAIMS.md` said the enum-variant reroute carries its turbofish; its test shows only that the
qualified and the bare spelling get one verdict, and the claim now says so.

**What closes it:** a variant constructor's turbofish bound as the enum's type arguments before
the payload is checked against them, as a free generic function's turbofish is.

---

## A body that writes `F<B>` under a higher-kinded `F` is refused — OPEN

**Status:** Open (Low: it fails closed, a right program refused), pre-existing on `main`, neither
opened nor widened by car C8. Found 2026-11-27 by C8's last review (its S2). Pinned by
`known_gap_a_body_that_writes_f_of_b_under_a_higher_kinded_f_is_refused` in
`crates/sigil-runtime/tests/construct_slot_width.rs`, beside the control that writes no `F<..>`.
Owner: `sigil-compiler` type checker (`written_type_subst` in `type_check/resolve.rs`,
`type_is_concrete` in `type_check/expressions.rs`). Review point: before a higher-kinded generic's
body is meant to write its own `F<..>`.

**Vector:** a generic body is checked per instance, and the types it writes take the instance's
concrete bindings only. A higher-kinded `F` is bound to a type constructor, which is not concrete,
so it is not among them, and a written `F<B>` resolves as on `main`, to a type no one declared:

```sigil
fn map<F: * -> * + Functor, A, B>(xs: F<A>, f: Fn(A) -> B) -> F<B> {
    let r: F<B> = xs.fmap(f);   // T046
    return r;
}
```

The same function with `return xs.fmap(f);` and no written `F<..>` returns 1040. The other
spellings are refused as well (listed in the entry "A generic signature skips the arity check",
above). The arm `resolve_written_type` keeps for a
`TypeCtor` binding would apply only once such a binding reaches the substitution.

**What closes it:** an instance's binding of a higher-kinded parameter to a type constructor kept
in the substitution its written types take, with the written arguments applied to it.

---

## An unborrowed array passes for a slice parameter — OPEN

**Status:** Open. Found 2026-10-04 in SR-032's sixth review; pre-existing, measured the same on
`main` (`77b85c2`). Pinned by `known_gap_unborrowed_array_passes_for_a_slice_parameter` in
`crates/sigil-runtime/tests/construct_slot_width.rs`, which is written to fail when the gap is
closed. Owner: `sigil-compiler` type checker (`type_compatible`). Review point: any change to
slice coercion or to `type_compatible`'s slice arm.

**Vector:** `type_compatible`'s slice arm is commented as the coercion of a borrowed array
(`&[T; N]` for `&[T]`), but a borrow is already typed as a slice (`infer_borrow_expr`), so the arm
matches only an unborrowed `[T; N]`, and no coercion builds a slice at the call. So `count(arr)`
for `xs: &[i32]` with `arr: [i32; 3]` reads the array's first element as the slice's length (7);
`count(&arr)` reads 3.

---

## A type argument left `Type::Error` with no diagnostic — OPEN

**Status:** Open, narrowed twice on 2026-11-12, once on 2026-11-13 and once on 2026-11-15.
Remediation defect ST-1's first review (C3): a value can no longer be written into a part its
place's type leaves unknown where the type checker sees the write (`fills_unknown_part`), so the
first vector below is refused, pinned with the other writes by
`a_value_written_into_a_part_its_place_leaves_unknown_is_refused`.
Car C4 (remediation defect UT-1) closed the two vectors C3's second review found, both pre-existing
on `main`: while no error has been reported, a value written into a slot whose type is unknown as a
whole is refused (T071), and so is a `let (..)` of a value whose type nothing determined (T261),
which had panicked the compiler; pinned by `a_value_written_into_a_wholly_unknown_slot_is_refused`,
`destructuring_a_value_nothing_determined_is_refused` and
`a_whole_unknown_type_is_read_by_the_errors_reported_before_it`. C4's second review closed the
writes its first review found the rule did not see, also pre-existing on `main`: a returned value
(T049), and with it the error `?` passes on (T180) and a closure call's argument (T071); pinned by
`a_return_a_try_and_a_closure_call_into_a_type_nothing_determined_are_refused`,
`the_return_slot_witnesses_of_c4s_first_review_are_refused` and pipeline_differential.rs's
`unknown_return_slot_write` row. C4's third round closed a function value whose parameter such a
type argument typed, refused where a slot's parameter would fill it (T071, T041, T049); pinned by
`a_function_value_whose_parameter_nothing_determined_is_refused`. C4's round-3 review found two
more carriers, both the same on `main`: a generic record or enum that carries such a function
value whole, which stays open (UT-2, the next entry), and an associated function's argument,
which was not checked at all and is since car C5 (AF-1, the entry after it). Found 2026-10-04 in
SR-032's sixth
and seventh reviews; pre-existing, measured the same on `main` (`77b85c2`). Pinned by
`known_gap_unreported_error_type_argument_gets_no_diagnostic` and
`known_gap_condition_on_a_value_nothing_determined_ends_in_an_internal_code` in
`crates/sigil-runtime/tests/construct_slot_width.rs`, each written to fail when its part is closed.
Owner: `sigil-compiler` type checker (`infer_path_expr`'s qualified unit variant, the unbound type
parameters of Fallback 2's enum construct, and each check that skips a whole `Type::Error` as
already reported). Review point: before any claim that a `Type::Error` was reported where it arose.

**Vector:** two sources type a value with `Type::Error` and no diagnostic, and a check that reads a
whole `Type::Error` as already reported lets a use of such a value through.

- `let mut o = Option::None;` is typed `Option<Error>`, and `o = Some(x)` with `x: i32` was then
  accepted. `Type::Error` is compatible with every type, so SR-032's fit of `pick(d, o)` for
  `pick<T>(d: T, o: Option<T>)` with `d: i64` passed `Option<Error>` for the `Option<i64>` slot,
  and the instance read the 4-byte payload as 8 bytes (4294967301). Since 2026-11-12 the
  assignment is refused (T045): it fills the part `o`'s type leaves unknown. `Option::None` itself
  is still `Option<Error>` with no diagnostic.
- A type parameter that no payload binds and no expected type names: in the `Either::R(r)` arm
  of `let e = Either::L(7);`, `r` has that type. `let y: i32 = r + 1;` passes the type checker,
  and the backend panicked on the operand it could not lower ("unsupported binary op Add for type
  Unit"), measured by probe on `main` (`7693116`) and on SR-032's seventh-review head. Since
  IR-01 e (2026-11-10) the backend refuses every binary operation on such an operand (Y002): the
  operand lowers to a unit, which carries no value, so `r + 1`, `r == 1` (which passed `check` and
  failed wasm validation when run) and `r == x` for an `i32` `x` (which compared the unit's
  placeholder) are each refused, pinned by
  `operation_on_an_unbound_type_parameter_is_refused_by_the_backend`. The type argument itself
  still gets no diagnostic, and a use of `r` that is not an operator or a `let (..)` is not
  refused, which is what stays open here. Where the type checker compares a value with a typed
  slot, a write into a part or a slot nothing determined is refused (C3, C4 and C4's second and
  third rounds): an assignment, a generic call's argument, field or payload, a method's argument,
  an array literal's element, a returned value, the error `?` passes on and a closure call's
  argument, and a function value meeting a slot whose parameter would fill a part its own
  parameter leaves unknown, which would let the slot's caller write there (the slot's type is
  compared with the value's parameters the other way round), and since car C5 an associated
  function's argument, which was not compared with its parameter at all (AF-1). One place still
  lets such a write through, OPEN and the same on `main`: a generic record or enum that carries
  such a function value whole fits a concrete instance, since a named type's type arguments are
  compared one way (`H<Error>` for `H<(i64, i64)>`; UT-2, the next entry). The rest have no slot a type
  argument can leave unknown: `if` and `match` are
  statements, `break` carries no value, a record literal has no update form and a parameter no
  default, and an effect's operations and an actor's messages take no type parameter. So, but for
  that one, such a value holds nothing on a path that runs, and a read of it (`let s = r;`, a
  call argument, a return of the value itself) compiles as dead code. Some reads end in an
  internal code, the same
  on main: a condition on such a value (`if t`, `while t`, `t && true`, a match guard `if t`)
  reaches the formal verifier, which refuses the module (I013), and `!t` and a literal, range or
  slice pattern matched against it are refused by the lowering, which meets the unit the value
  lowers to (Y002); pinned by
  `known_gap_condition_on_a_value_nothing_determined_ends_in_an_internal_code`. An out-of-range
  literal beside it (`r + 5000000000`) is reported (T041), as on main, pinned by
  `out_of_range_literal_beside_an_unreported_error_is_reported`.
- Closed by car C4: a write into a slot whose type is unknown as a whole. A type parameter bound
  only by an unknown part is `Error` as a whole too, with no diagnostic (`T` in
  `apply(Err(5), d, f)` for `apply<T, E>(r: Result<T, E>, d: T, f: Fn(T) -> i64)`), and
  `fills_unknown_part` left a whole `Error` out as a value poisoned where its error was reported,
  so a value written into a slot of that type was accepted and laid out at its own types:
  `apply(Err(5), (1, 40), rd)`, its `Option::None` form and `Err(4).unwrap_or(Err(5))` then
  `r = Ok((1, 40))` returned 171798692840 where 1040 is meant; a generic record's field, a generic
  enum's payload, a `Vec` push, the `R` arm of `put_r(Either::L(7), (1, 40), k)` and
  `rdt(Err(5).unwrap_or((1, 40)))` read 0; the scalar `Err(4).unwrap_or(7)` built a module the
  engine refuses. The rule now reads a whole `Error` as unknown while no error has been reported
  (`error_reported`: an error types its value so where the error is pushed, so until one is, every
  `Type::Error` is a type nothing determined), and refuses each of these writes (T071), once. After
  an error it stays quiet, adding no second code to a program refused anyway. An assignment into a
  local typed `Error` as a whole is still skipped (`check_assign`'s `place_ok`): such a local
  holds a value only where a write into a slot nothing determined was let through, and none is
  (the next item closed the last ones).
- Closed by C4's second review: a write the rule did not see, at a return slot, a `?` or a
  closure call. In an instance a type argument nothing bound typed the function's return slot
  wholly or in part, and the value returned into it was laid out at its own types:
  `rdt(conv(Option::None, (1, 40)))` for `conv<T>(o: Option<T>, x: (i64, i64)) -> T { return x;
  }` read 0, `return R::O(d)` as `R<T, i64>` after `R::X(5)` bound `T` and `return Ok(d)` after
  `Err(5)` read 171798692840, and two such returns built modules the engine refused. The local
  such a return initialized was live on a running path, so `place_ok`'s skip was reachable: `let
  mut t = conv(Option::None, (1, 40)); t = (1, 40);` read 171798692840. `?` writes the error it
  passes on into the return slot's error part, and calling a closure writes each argument into
  its parameter, which such a type argument may type too (`f(d)` in `callit<T>(o: Option<T>, f:
  Fn(T) -> i64, d: (i64, i64))` called with `Option::None`; passing the closure into that slot
  is a read, since the slot's parameter is the unknown one, but see the next item):
  each read 171798692840. Each write is refused now under the same guard, with its site's code
  (T049, T180, T071), and the assignment program with its return.
- Closed by C4's third round where the function type is written out: a function value whose
  parameter a type argument nothing bound typed. A function was walked at its result only, and
  `type_compatible` accepts `Error` both ways, so the `Fn(Error) -> i64` that came back from
  `pass(Option::None, rf)` (for `pass<T>(o: Option<T>, f: Fn(T) -> i64) -> Fn(T) -> i64`)
  fitted any concrete function slot and was called
  at that slot's type: `callrd(pass(Option::None, rf))` for a `Fn((i64, i64)) -> i64` caller read
  171798692840, entering through a generic argument, a generic record's field (no generic
  function at all), an enum payload, an array literal or a method argument, and leaving through
  a non-generic argument, a `let` annotation, another generic's binding or a concrete return type
  (eleven programs in C4's second review). Parameters are compared the other way round now, in
  `type_compatible` and `unknown_part_filled`: a function whose parameter leaves a part unknown
  is refused where a slot's parameter would fill it (T071, T041, T049). The second is not
  redundant: a generic's argument whose formal mentions a function type is fitted to the instance
  alone (`fit_to_instance_slot`), which never asks `type_compatible` about the function pair, so
  `app((1, 40), pass(Option::None, rf))` for `app<U>(x: U, f: Fn(U) -> i64)` is refused by the
  walk alone (T071), and read 171798692840 with the rule in `type_compatible` only. Passing a
  concretely typed function into a slot whose parameter is unknown stays a read, so
  `Option::None.map(rf)`, `Err(5).and_then(g)`, `Ok(p).map_err(g)` and
  `apply_or(Option::None, rf, 9)` keep their values. The cost, fail-closed: such a laundered value
  re-typed at its true type, `callrd(pass(Option::None, rf))` for a `Fn((i32, i64)) -> i64`
  caller, returned 1040 and is refused too (T071); giving `Option::None` its type
  (`let o: Option<(i32, i64)> = Option::None;`) returns 1040. A second class is refused at the
  same cost: a closure literal in a generic body whose own parameter is a function over the
  unknown `T`, as in `mkh<T>(o: Option<T>) -> Fn(Fn(T) -> i64) -> i64 { return fn(g: Fn(T) ->
  i64) -> i64 { return 9; }; }` called as `mkh(Option::None)`. The closure's annotation keeps `T`
  where the instance's slot has the unknown part, and the walk, turned at each of the two
  parameters, reads `T` there as a write into it. Three such programs in C4's round-3 review,
  which ran on `main` (two returned 9, one 1040), are refused, at the generic's return (T049,
  two) or as another generic's argument (T071, one); the same body with `T` bound was refused on
  `main` already (T049), so the unknown `T` alone had let them through. Not closed: a generic
  record or enum that carries such a function value whole (`H { o: Option::None, f: rf }` passed
  to `callh(h: H<(i64, i64)>)`), which reads 171798692840 (UT-2, the next entry). An associated
  function's argument (`R::make(pass(Option::None, rf))` for `make(f: Fn((i64, i64)) -> i64)`)
  read so too until car C5 held it to its parameter's type (T071; AF-1, the entry after it).
- Closed by car C4: destructuring such a value. `let r = Err(5); let t = r?; let (a, b) = t;`,
  `let t = Err(5).unwrap_or((1, 40)); let (a, b) = t;` and a `match` arm's `let (a, b) = t;` for
  the half `R::X(5)` leaves unknown passed the type checker, and `sigil check` panicked in the
  lowering ("ICE: unresolved local during AIR lowering", `lower_expr_to_var_at`). The cause was in
  the type checker: the destructure read a whole `Error` as poisoned upstream and bound `a` and `b`
  with no statement, so the lowering met them unbound at their first use (an unused destructure
  compiled). It is refused now while no error has been reported (T261); the `unwrap_or` form is
  refused at its write (T071), and its destructure, after that error, is not reported again.

---

## A generic record or enum carries a function parameter nothing determined out whole — OPEN

**Status:** Open (remediation defect UT-2). Found 2026-11-15 in C4's round-3 review (its B1);
pre-existing, measured the same on `main` (`a583ea7b`) and at C4's heads. Pinned by `known_gap_generic_record_or_enum_carries_a_function_parameter_nothing_determined` in
`crates/sigil-runtime/tests/construct_slot_width.rs`, which is written to fail when the gap is
closed. Owner: `sigil-compiler` type checker (the `Named` arms of `type_compatible` and
`unknown_part_filled` in `type_check/resolve.rs`); which route closes it is the project owner's
decision. Review point: before any claim that a value whose type nothing determined cannot be
written into (the entry above), and with any change to how a named type's type arguments are
compared.

**Vector:** `type_compatible` and `unknown_part_filled` compare a named type's type arguments in
step, one way, with `Type::Error` fitting any. So `H<Error>` fits `H<(i64, i64)>` even where `H`
puts `T` under a function's parameter, and the function the record carries is then called at the
concrete type. C4's third round compares a function's parameters the other way round where the
function type is written out (`let k = h.f; callrd(k)` is refused), not where a type argument
stands for it:

```sigil
fn rdt(t: (i32, i64)) -> i64 { let (a, b) = t; return a.as_i64() * 1000 + b; }
record H<T> { o: Option<T>, f: Fn(T) -> i64 }
fn callh(h: H<(i64, i64)>) -> i64 { let k = h.f; return k((1, 40)); }
// in tool_main:
let rf = fn(t: (i32, i64)) -> i64 { return rdt(t); };
let h = H { o: Option::None, f: rf };   // H<Error>: only `Option::None` binds `T`
return 0 - callh(h);                     // reads 171798692840; 1040 is meant
```

Fifteen programs in the review read 171798692840 on `main` and at C4's heads, and their three
twins, which give `Option::None` its type and call at the closure's own, return 1040: the record
or the enum built with `Option::None` or `Err(5)` in the field that would bind `T`, or around a
function value a generic laundered (`pass(Option::None, rf)`), then passed whole to a concrete
parameter, a `let` annotation, a return slot, a generic's slot an earlier argument bound, an
array literal beside a concrete element, a generic method's argument or a method's receiver.

**What closes it:** either of two routes; the test above fails when either lands. (1) Variance:
a named type's type parameter that its declaration puts under a function's parameter is compared
the other way round as well, in `type_compatible` and in the walk, as a function's own parameters
are since C4's third round. That closes this carrier, if it reaches the generic paths too: a
scratch change comparing a declared record's or enum's type arguments the other way round in
`type_compatible` alone refused 13 of the fifteen, and the two whose value passes through a
generic's instance (a slot an earlier argument bound, a generic method's argument) still read
171798692840, as `app((1, 40), pass(Option::None, rf))` needed the walk in C4's third round
(measured 2026-11-15). (2) The root fix: a type nothing determined gets a representation of its
own in place of `Type::Error`, and is resolved, or refused where it was left open (here, at
`H { o: Option::None, f: rf }`). That closes the class this entry and the one above share, of
which this is the fourth carrier found (C3's second review found the first, C4's first and
second reviews the next two).

---

## An associated function's arguments were not checked — CLOSED (car C5, 2026-11-15)

**Status:** Closed 2026-11-15 by car C5 (remediation defect AF-1) in the `sigil-compiler` type
checker (`infer_associated_fn_call` in `type_check/expressions/methods.rs`), in two rounds, its
texts corrected after its last review. Found 2026-11-15 in C4's round-3 review (its B2);
pre-existing, measured the same on `main` (`a583ea7b`). Pinned by
`an_associated_functions_argument_is_held_to_its_parameter_type` (C4's known-gap test, made a
regression test), `a_generic_impls_argument_is_pinned_as_a_generic_functions_is`, and
`a_short_turbofish_differs_between_the_associated_and_free_forms` (a difference that remains,
pinned as it behaves) in `crates/sigil-runtime/tests/construct_slot_width.rs`,
`generic_impl_associated_function_concrete_row_is_enforced` (with a closure-typed local's row) in
`crates/sigil-compiler/tests/row_position_shape_census.rs`, and
`associated_function_argument_is_refused_by_the_oracle_and_declined_by_the_shadow` in
`crates/sigil-runtime/tests/pipeline_differential.rs`. Review point: with any change to
`infer_associated_fn_call` or to a free function's argument rule.

**Vector:** an associated function call (`R::name(args)`, an impl function without `self`) checked
its arguments for their count and for an integer literal that did not fit a concrete parameter
only (CF-I3). Any other argument was passed as it was, where a free function's is held to its
parameter's type (T071). No generic and no unknown type was needed:

```sigil
fn rdt(t: (i32, i64)) -> i64 { let (a, b) = t; return a.as_i64() * 1000 + b; }
record R { n: i64 }
impl R {
    fn take(t: (i32, i64)) -> i64 { return rdt(t); }
}
// in tool_main:
let p: (i64, i64) = (1, 40);
return 0 - R::take(p);   // read 171798692840; T071 now, as a free `take(p)` is
```

So did a `Fn((i32, i64)) -> i64` for `R::make`'s `Fn((i64, i64)) -> i64` parameter, a generic
impl's concrete parameter, an impl in another module (`R::take(p)` after `use sigil::lib;`), and a
function value C4's third round refuses at a free function's argument, passed to `R::make`
(`R::make(pass(Option::None, rf))`, where `callrd(pass(Option::None, rf))` is T071) or to a
generic impl (`Bx::run((1, 40), g)`). A `bool` for an `i64`, at `R::inc` or at a generic impl's
`T` a literal bound, passed `check` with no diagnostic, and the engine refused the module the
compiler built (R803, "failed to compile").

**The fix:** each argument is held to its parameter's type by the rule a free function's call
uses, through the same functions. An impl with no type parameters checks each argument as a call
resolved to a free function does (`check_resolved_argument`). A generic impl's associated function
does what a generic function's call does: each argument is pinned with the bindings its type
parameters have so far (a turbofish on the function's segment first, `Bx::mk::<i32>(..)`, then
each argument in turn, `ArgSlots::Generic`), fitted to the instance once they are bound
(`narrow_argument_to_instance_slot`), and a function-typed argument is held to its parameter's
effect row (`bind_and_check_effect_rows`, E001). CF-I3's own check is subsumed: an integer literal
that does not fit is reported once, by the rule. So a literal at a generic impl's `T` is narrowed
to the instance (`Bx::add(a, 40)` with `a: i32` returns 1040, where it built a module the engine
refused); an argument built from a literal after `T` is bound takes the instance's width, as its
free twin does (`Bx::un(a, Option::Some(1040))` with `a: i32` returns 1040, and so do `Ok(..)`, a
generic record literal, a user generic enum, these inside an array or a tuple, and `Vec::new()`
for a `Vec<T>`); a closure performing `Log` for a generic impl's `f: Fn(i64) -> i64 ! { }` is E001,
as at a generic function; and `Bx::mk::<i32>(true)` is T071, where the turbofish was parsed and
ignored (it returned 7). The first round inferred each argument against the unsubstituted formal
and refused an argument built from a literal (T071 where the free twin ran, its first review's
B1); the second round pins it. Three differences from the free form remain, none reading a wrong
value. Two are pre-existing and outside argument types: an arity mismatch reports T131, where a
non-generic free call's is T070 and a generic free call gets no arity code (it ends in the taint
pass's internal code, I013, or in T150 when the missing argument alone bound a type parameter);
and `let u = R::f(1)` on a function that returns nothing runs where a free call's is T073. The
third is a turbofish shorter than the impl's type parameters: it seeds the leading ones and the
arguments bind the rest, where a free generic function's call takes its turbofish alone. So
`Pr::pmk::<i32>(1, 40)` returns 1040 where `pmk::<i32>(1, 40)` is {T054, T253}, and with a
phantom `B` it reverses: `Pr::tag::<i32>(5)` is T150 where `tag::<i32>(5)` returns 1040 (pinned
as it behaves). Before the second round the turbofish was ignored here, and five of the review's
six such pairs answered as they do now; the sixth, `let p: Pr<i32, i64> = Pr::pmk::<i32>(1, 40)`,
was T041 and returns 1040 since (its free form is {T041, T253}). Aligning the short list with the
free path is recorded for R1.

**The other call forms,** one probe each (2026-11-15, before and after the fix): a free function,
a call through a module path (`lib::take(p)`) and a closure-typed local are checked (T071), as
before. A method with a receiver was not checked until car C6 (MA-1) held its argument the same
way (the arity entry above, narrowed). An enum takes no
associated function (`E::take(p)` is T072, no such variant), and `lib::R::take(p)` and
`Self::take(p)` are not call forms ({T060, T132}), nor is a turbofish on the impl's path
(`Bx::<i32>::mk(..)`, P001). A turbofish on the function's segment is honoured, as above, with
the short list's difference. A type argument that names a type parameter of the enclosing function
or impl did not resolve to it until car C8's last commit (`turbofish_type_args` resolved with none
in scope), so the call was refused, as a free generic function's call with such a turbofish was.
That refusal was a cost of the second round: three programs that ran before it were refused, none
of them tracked (none of the 658 tracked `.sigil` files writes the spelling). Since car C8's last
commit the type argument takes the instance's substitution (`resolve_written_type`, LA-1, the arity
entry above) on both paths: `Bx::bmk::<U>(u)` in `fn wrap<U>(u: U) -> Bx<U>` and `Bx::bmk::<T>(v)`
inside `impl Bx<T>` return 1040 again and `St::empty::<U>()` in a generic body returns 7, as do
their free twins (pinned by `a_type_a_generic_body_writes_is_substituted_per_instance` in
`construct_slot_width.rs`). A turbofish names
the impl's type parameters only, so `Bx::pick::<i64>(a, 1040)` with `a: i32`, on a generic impl's
`fn pick<U>`, binds `T`, not `U`, and is T071 since the second round (it returned 1040). An
associated function with type parameters of its own (`fn pick<U>`) is not handled by this path:
on an impl with none, a call to one ends in an internal code at the taint pass (I013); on a
generic impl one call runs (`Bx::pick(a, 1040)` returns 1040). Calls at two instances of `U`
shared one instance until car C7 (IK-1, the next entry), and the second call ran the first's body
at the first's layout: where the two layouts made a module the engine refused the outcome was
R803 (o6 in C5's second review), and elsewhere a wrong value (`Bx::rd2(k, p)` then
`Bx::rd2(k, q)`, with `p: (i64, i64)` and `q: (i32, i64)`, returned 171798691841000: m1 in C6's
last review), each the same on `main`. Since car C7 each instance is checked at its own types:
o6 returns 1040, and m1 is T054, as its second call alone (m1b) is.
The self-hosted compiler emits no module for an associated function call, a well-typed one
included (its `!!` poison), so it declines these programs rather than answering them.

---

## Two instances of one generic shared an instance key — CLOSED (car C7, 2026-11-17)

**Status:** Closed by car C7 (remediation defect IK-1, High): distinct keys in its first commit, and
a backstop after its second for the spellings that still coincided (C7's first review, its B1:
IK-1's third part). Found 2026-11-16 in C6's last review (its B1); pre-existing, measured the same
on `main` (`a1083a19`) and at C6. Pinned by `two_instances_of_one_generic_are_checked_apart` and
`one_instance_name_serves_one_instance` in `crates/sigil-runtime/tests/construct_slot_width.rs`.
Owner: `sigil-compiler` (the instance key: `mangle_type` in `air.rs`, an associated function's key
in `type_check/expressions/methods.rs`, and the backstop in
`MonomorphTracker::reserve_specialization`, `type_check/types.rs`). Review point: before any claim
that each instance of a generic is checked at its own types. Three routes the backstop did not reach
are the next entry: two generics that spell one key, closed since car C8's first commit, which binds
a key to its generic as well; a record instance at `unit`, closed since car C8's second commit,
which compares a record instance's layout where the lowering files it; a method beside a plain
function of its spelling, closed since car C8's third commit, which refuses two declared functions
of one name in name resolution. The two keys this car left, a state marker and a capability's
deadlines, are the entry "Typestate states and capability deadlines are missing from the instance
key", below, where the audit of 2026-11-22 probed both.

**Vector (before the fix):** the type checker files each instance of a generic under a key built
from the generic's name and its type arguments, and checks a body the first time its key is seen;
a later call with the same key reuses that body. Two routes gave two instances one key. Every
function type mangled to `fn`, so a free generic (m3), a method's own type parameter (f8) or an
impl's (p4, found in this car's survey) called at two function types had one key; and an
associated function's key held its impl's type arguments only, so `Bx::rd2<U>` called at two `U`s
had one (m1). The first instance's body, checked at its own types, then served the second, whose
argument was read at the first's layout:

```sigil
fn rdt(t: (i32, i64)) -> i64 { let (a, b) = t; return a.as_i64() * 1000 + b; }
fn ap<T>(g: T, a: (i64, i64)) -> i64 { return g(a); }
// in tool_main:
let p: (i64, i64) = (1, 40);
let s: i64 = ap(fn(t: (i64, i64)) -> i64 { let (a, b) = t; return a * 1000 + b; }, p);
return 0 - ap(fn(t: (i32, i64)) -> i64 { return rdt(t); }, p);   // reads 171798692840
```

The second call alone is T071 (m3b), as is the concrete twin of its instance (f5). f8 and p4 read
171798692840 too, and m1 171798691841000, where its second call alone is T054 (m1b). Where the two
layouts made a module the engine refused, the outcome was R803 instead (o6, the entry above). Six
more programs in the review showed the same fusion behind a type the body writes: a `let` annotation
naming the type parameter (`let h: T = g;` before `h(a)`), a `Vec<T>` local, a closure's parameter
annotation, and a `let` annotation in a method's or an associated function's body. They were refused
only because such a written type did not resolve (LA-1, above), and fixing that cause alone would
have let them through to this hole, which is why car C7 closed this first; since car C8's last
commit, which resolves the written type, each is refused with its second instance's code, as m3, f8
and m1 are.

**The fix:** a function type is mangled by its parameters, its result, its linearity and its effect
row (`$fn{n}` ... `$ret__` ... `$eff{k}`, injective by its counts), and an associated function's own
type arguments join its key, as a method with a receiver's do (N5-PRD). Each instance is checked at
its own types: m3, f8 and p4 are T071 and m1 is T054, each its second call's code, and the six that
write the type are refused with ordinary codes (each with its second instance's code since car C8's
last commit). Instances that were right stay right: two `Vec`s of different function types (v1), o6
(1040 now, as its concrete twin returns), and a generic record, a generic enum and a tuple at two
function types (p5, p6, p7). Measured 2026-11-17 at the first commit, against C6 (`02d76102`): over
7,455 programs (the 658 tracked `.sigil` files, 4,908 programs embedded in `crates/`, 1,889 of lane
C's witnesses and probes) 15 verdicts move, all lane C's witnesses, none from refused to accepted.
The emitted module (`check --emit-wasm`) of every tracked program is byte-identical (437 modules), a
planted one-byte change detected. Of the programs embedded in `crates/`, one module moves:
`capture_stored_in_generic_field` in `closure_capture.rs`, whose instance at a function type is
renamed from `tool::Holder__run__fn` to `tool::Holder__run__$fn1__i64$ret__i64$eff0` (483 to 504
bytes), its result (15) unchanged and its test passing; C7's first review found it among 3,021
embedded modules, with an extraction that decodes every string literal, where the 4,908 programs
measured above had missed it. 14 witnesses' modules move too, 7 now refused and 7 renamed with the
same results but o6's. The parity manifest is untouched. The self-hosted compiler keys no function
type (`mn_mangle_tag`, which skips such an instance) and keeps a method's own type parameters
generic (AG-E4), so nothing it mirrors moves, and there is no succession.

**The survey (every place an instance key is built), one probe each:**
- A free generic function (`calls.rs`): fixed here (m3).
- A method with a receiver, keyed by the impl's and its own type arguments
  (`build_mono_impl_method_mangled_name`): fixed here through the function-type spelling (f8 at
  its own, p4 at the impl's).
- An associated function of a generic impl: fixed here (its own type arguments joined; m1). An
  impl with no type parameters has no instance (one emission), and a call there to a function
  with its own type parameters ends in I013 at the taint pass (the entry above).
- A generic enum's instance (`register_concrete_enum`, three sites): distinct now, and reserved
  through the backstop below, so two instances under one key at other type arguments are refused
  (T285); at two function types it reads back right before and after (p6).
- A generic record's instance: filed by its mangled name where the lowering builds its field layout
  (`collect_named_instantiations`, read by the lowering's field access), the first filed layout
  serving every instance of that name, and never reserved, so the backstop does not see it. At two
  function types it reads back right (p5), since a function value's layout does not depend on its
  type; at the unit type beside a record named `unit` it reads another layout (the next entry).
  Since car C8's second commit the lowering lays out every instance a name stands for where it files
  the name, and a second layout that differs from the first refuses the program (Y003); instances
  whose fields lie alike share one layout, and neither a state marker nor a capability's deadlines
  reach a layout (by reading, not probed).
- A tuple's name: inert (its read path keys on the tuple type, not the name); p7 right before and
  after.
- Left, and registered in the entry "Typestate states and capability deadlines are missing from the
  instance key" (below): a state marker, dropped from every key by design, and a capability type's
  deadlines, which `mangle_type` leaves out of `cap_{name}` (the backstop below compares deadlines,
  so a pair at one capability with two deadline lists is refused since; state markers it drops, as
  the key does).

**The backstop (C7's first review, its B1).** Three more spellings coincided with a key's: a record
named `ref_P` spells as `&P` does (and one named `mut_P` as `&mut P`), a record named `error` as a
type nothing determined, and a function or method named like an instance (`ap__i64` beside `ap<T>`
called at `i64`, `get__i64` beside `get<U>`). Each read a wrong value (171798692840,
171798691842040, 777, 3113) or built a module the engine refused, on `main` and at the car's first
commit. They are not given spellings of their own; instead a key is held to the type arguments it
was first reserved with: where an instance key is reserved (`reserve_specialization`, which serves a
free generic's call, a method's, an associated function's and an enum instance), a key already bound
to other type arguments is refused (T285), and so is a key that is the name of a function or method
the program declares, whichever is written first (the declared names are known before any body is
checked). That covers spellings nobody probed where the type arguments differ, renames nothing and
moves no module. As car C7 landed it bound a key to its type arguments, not to the generic that
reserved it, so two generics whose instances spell one key at the same type arguments shared one
body; since car C8's first commit it binds the generic too, and the second generic's reservation is
refused (T285). It reserves instance keys only, so a record instance the lowering files by name and
a declared function sharing a method's name are not its to see (C7's last review); car C8 checks
each where it is filed (the next entry). The comparison takes the arguments as the key spells them:
a literal's type as `i64` (so `id(a); id(1040)` stays one instance), state markers dropped (one
instance serves every state, by design), a capability's deadlines compared. Measured 2026-11-17: the
eight witnesses are refused (k11k twice, its function's key and its `Option` instance's), their four
controls keep their answers (2080, 2080, T071, T071), v1 and o6 still return 1040, and
over 13,137 programs (the 658 tracked `.sigil` files, 9,848 programs embedded in `crates/` by two
extractions, 2,631 of lane C's witnesses and probes) no tracked or embedded program is refused: the
18 refusals are all name-collision witnesses. The sweep reads programs written as literals and
cannot see one a test builds at run time; the workspace lane found five such programs this does
refuse, rows of lane T's NC-2 and NC-3 tests (`taint_join_soundness.rs`) that pair a generic's
instance with a free function spelled like it (`gk<i64>` and `gk__i64`), refused before (T001, I013)
and T285 now, which narrows the entry "A call by a name two functions share is walked against the
first one defined" to its method half, closed in turn since car C8's third commit (N002). At car
C8's last commit, which lets a written type through, it refuses nothing more: m1c and m1g (an
associated function's own type parameter at two instances, through a written type), refused before
it with T049 and T071, return 1040, and over 8,400 programs (the 658 tracked `.sigil` files, 5,101
programs embedded in `crates/` in car C8's trees and `main`'s, 2,641 of lane C's witnesses and
probes) T285 refuses the same 51 programs at car C8's third and last commits. R1 keeps
the completeness work: spellings that cannot coincide (a `$` in `ref_`, `mut_`, `ptr_`, `mutptr_`,
`cap_` and `ActorRef_`), so such programs compile instead of being refused, and `__` reserved in
function names (NC-3's family).

---

## One spelling, two functions or two layouts: three routes C7's backstop does not reach — CLOSED (car C8)

**Status:** Closed (High), three routes, each pre-existing: measured the same on `main` (`ebee71b3`,
by C7's last review) and at car C7's head, where the backstop is. Found 2026-11-17 by C7's last
review (its B1, B2 and S1); closed by car C8: two generics that spell one key by its first commit,
which binds a key to its generic as well, and since its third at their two declarations; a record
instance at `unit` by its second, which compares a record instance's layout where the lowering files
it; a method beside a plain function of its spelling by its third, which refuses two declared
functions of one name in name resolution. Pinned by `two_generics_that_spell_one_key_are_refused`,
`a_record_instance_at_unit_beside_a_record_named_unit_is_refused` and
`a_method_beside_a_plain_function_of_its_spelling_is_refused` in
`crates/sigil-runtime/tests/construct_slot_width.rs`, each beside its control. Owner:
`sigil-compiler` (the instance key's reservation, `MonomorphTracker::reserve_specialization` in
`type_check/types.rs`; the lowering's record layouts, `collect_named_instantiations` in `air.rs`;
name resolution's duplicate check, `resolve_module_items` in `name_resolution.rs`; the lowering's
function table, `lower_checked` in `air.rs`). Review point: before any claim that each function or
instance a program names is compiled from its own body at its own layout.

**Vector:** C7's backstop (the entry above) binds an instance key to the type arguments it was first
reserved with, not to the generic that reserved it, and it reserves instance keys only. Three routes
give two things one name and one of them the other's body or layout:

1. Two generics whose instances spell one key at the same type arguments: a free generic `Bx__rd<T>`
   beside the method `Bx<T>::rd`, both at `i64`, file one instance, and the second call runs the
   first's body. g09 reads 171798691842040 where 2080 is meant (the free generic named `Bx_rd`, its
   control, returns 2080); beside a generic impl's method, an associated function, a method with a
   type parameter of its own or a trait impl's method (g04, g08, g10, g12, p08) the wrong function
   runs, 2080 or 14 where 1047 is meant, by which of the two is called first; g02 builds a module
   the engine refuses (R803). Closed since car C8's first commit: the key is bound to the generic
   that reserved it as well as to its arguments, so the second generic's reservation is refused,
   each of the eleven exactly T285, the control unchanged. Since car C8's third commit each pair is
   refused before any instance, at its two declarations (N002): name resolution files a method by
   its mangled name with the module's item names.
2. A generic record's instance at the unit type beside one at a record named `unit`: the lowering
   files a record instance's layout by its mangled name, the first filed layout serving the rest,
   and `unit` spells both the unit type (a field of width 0) and the record. r01 reads 171798693872
   where 1040 is meant, r02 (the other order) 40 and w02 (the same through two generics)
   171798693864; `Bx` at the unit type alone, beside a record named `unt`, returns 1040 (r03). The
   enum and function twins are refused (T285), since their keys are reserved. Closed since car C8's
   second commit: the lowering lays out every instance a name stands for where it files the name and
   refuses a second layout that differs (Y003), each of the three exactly; r04 (`Bx` at `&P` beside
   `Bx` at a record named `ref_P`, both fields one pointer) still returns 2080, its layouts alike.
3. A method beside a plain function spelled like its mangled name: `Cx::get` and a plain `Cx__get`
   of one signature share one name, and one body runs for both: n01 returns 14 and n01b (the plain
   function defined first) 2080 where 1047 is meant; named apart (`Cx_get`) it returns 1047. This is
   the unlabelled form of NC-3's method group (the entry "A call by a name two functions share is
   walked against the first one defined"), whose taint-labelled witnesses do not compile. Closed
   since car C8's third commit: name resolution files each method by its mangled name with the
   module's item names, so the pair is refused at its two declarations (N002), n01 and n01b exactly,
   in either order; named apart it still returns 1047. Its regression test,
   `a_method_beside_a_plain_function_of_its_spelling_is_refused`, quotes n01, n01b and the control.
   No test pinned the route before that commit. Written as literals in a test file while production
   still accepted them, n01 and n01b entered the self-host parity corpus, and its gate failed on
   both on car C7's pull request (2026-11-22; `shp_divergence_is_exactly_the_pinned_set` in
   `crates/sigil-runtime/tests/selfhost_backend_parity.rs`, whose pinned set is empty and
   shrink-only): the self-hosted compiler also ran one body for both, the other one, its modules
   returning 2080 for n01 and 14 for n01b, and 1047 named apart (the certified self-hosted source
   compiled on the reference interpreter and run with the forge's allocator, a harness that
   reproduces production's 14, 2080 and 1047 on production's modules). That gate compares only the
   programs production accepts, so the pair, refused, is no longer in it.

Behind a type the body writes (LA-1, C6's cost) the first two routes' written twins were refused on
`main` only because the written type did not resolve (w03 and w03b T046, w01 and w01b T071), which
is why car C8 closes these routes before its cause fix. Since its third commit the first route's
twins are refused at their two declarations (N002); since its last commit, which resolves the
written type, the second route's twins reach the lowering's layout comparison and are refused there
(Y003), each exactly (`two_routes_are_refused_behind_a_type_the_body_writes` in
`crates/sigil-runtime/tests/construct_slot_width.rs`).

**Closed by:** car C8, in its first three commits, before its cause fix: a key bound to its generic
as well as its type arguments (route 1); a record instance's layout compared where the lowering
files it (route 2); two declared functions with one qualified name refused by name resolution's
duplicate check (route 3), with the lowering's function table checking each name it files. These
check identity where a name is filed; a registry nobody has listed is not covered. Recorded, not
built: a spelling with an unambiguous join (R1), and a reservation of the spellings user names may
take.

**Its cost (car C8's third commit):** the rule refuses two declared functions of one qualified name
whatever their instances and whichever of them is called, so programs `main` ran right are refused
too: the review's g13, a free generic `Bx__get<T>` at `bool` beside the method `Bx<T>::get` at
`Bx<i64>` (two keys), returned 1047 on `main` and at car C8's first two commits and is N002 since;
and a method beside a free function of its mangled name where only one of the two is called and it
is the one defined last, which `main`'s function table, keeping the last of a name, ran right (c02,
the method called, 1040; c02c, the free function, 7; C8's first review, its N1). All three are
pinned as the last rows of `two_generics_that_spell_one_key_are_refused`. Where the one called is
defined first, `main` ran the other body (c02b read 7 and c02d 1040), and the refusal is a fix.
So is NC-3's sh9 in the twelve orders that were accepted (the free function first, where one body
ran for both calls), which its entry asks to give one ordinary verdict in every order. Name one of
the two apart (`Bx_get`). None of the 658 tracked `.sigil` files is refused by it; of the programs
embedded in `crates/` other than the rows pinned for this cost, the only ones it newly refuses are
n01, n01b, the duplicate-name census's fixture for the pair and, built at run time by its test, the
audit's program behind "A free function named like a mangled method defeats the effect check"
(below), each a wrong program.

**Where a name is filed (car C8's survey, by reading):**
- The type checker's instance keys (`MonomorphTracker::reserve_specialization`: a free generic's
  call, a method's, an associated function's, an enum instance): checked, the type arguments since
  car C7 and the generic since car C8 (T285).
- The checker's declared function names (`declared_function_names`) against those keys: checked
  since car C7 (T285).
- The checker's enum instances (`register_concrete_enum`) and the lowering's enum registry built
  from them: filed after their key's reservation, so checked through it.
- The checker's per-instance bookkeeping (`cache`, `instance_homes`, `standing`) and its list of
  functions: filed under the keys reserved above; a lifted closure is named `{module}::__closure_N`
  by one counter, distinct among closures.
- Name resolution's item names, with each impl method's mangled name since car C8: checked (N002).
  Two impl blocks of one (trait, type) pair repeat each other's methods; that repeat is left to the
  coherence check (`validate_trait_impls`), which refuses every program holding one (T250 at the
  second block, or T248 or T249 at each), and whose T250 the self-hosted checker mirrors.
- The lowering's record layouts (`build_field_registry`): checked since car C8, by layout (Y003).
- The lowering's function table (`lower_checked`'s `function_ids`, where the last of a name won):
  checked since car C8 (Y003); the one name two functions could still take there was a function the
  source names like a lifted closure (`__closure_0`), refused before only by the formal check
  (I013).
- A tuple's name: inert (its read path keys on the tuple type).
- The wasm exports: left, registered in the entry "Two functions the table keeps apart can spell one
  wasm export" (below); measured for two modules' instances of one generic (I013), by reading for
  the rest.
- The type checker's records and enums (`universe.rs`), filed by their bare names: not checked
  across modules, so two modules' types of one name are one type. Left, registered in the entry "A
  type's bare name is its identity across modules" (below; C8's first review, its B1).
- The lowering's lookup of the function a built-in form compiles to (`builtin_helper`, `air.rs`),
  by the last segment of a name: not identity-checked, so a user's function of that name answers
  for the standard one. Left, registered in the entry "A built-in helper is found by the last
  segment of a name" (below; C8's first review, its B2).
- The effect check's lookup of a callee by name (`find_function`, `effect_check.rs`) and the formal
  check's (`graph_find_function`, `formal.rs`), each the first function of the name: safe because
  every program that compiles gives a name one function (N002 and T285 before both; the formal
  check runs after the function table's Y003). The effect check runs before that table, so a
  duplicate only the table catches (a function named like a lifted closure) can reach it, and the
  program is then refused at the lowering (Y003). C8's first review, its N4.
- Effect desugaring's maps of functions by name (`fn_ring`, its call counts and effect lists,
  `effect_desugar.rs`): keyed by name and run before the function table, so a duplicate they see is
  refused there (Y003); the names the desugaring adds hold a `$`. C8's first review, its N4.
- The taint pass's call summaries and its lookup of a function by name (`find_function`; NC-2,
  NC-3): by name, which the checks above leave one function's in every program they accept; a
  closure's key there holds a `#` (NC-1).
- Effect desugaring's synthesized enums and functions: their names hold a `$`, outside the
  identifier grammar.
- Two lookups by name the audit of 2026-11-22 registers, not this car's: the ambient standard
  library's modules, injected by name (the entry "A user module named like a standard one replaces
  it inside the standard library"), and a `match` pattern's variant, looked up by its written enum
  (the entry "A pattern's enum name is not checked against the scrutinee's type"), both below.
- Not examined: the capability and ownership passes' registries (`AuthorityRegistry`, the effect
  registry, the capability prover), outside this campaign's limits; the self-hosted compiler and the
  seed, which car C8 does not change.

**C7's last review, its N3:** the three programs it found refused only by the formal check's
internal I013 are refused with ordinary codes. g01 and g03 (a free generic beside a method's own
type parameter, and beside an associated function), each in both orders, are T285 since car C8's
first commit and N002 since its third, at their declarations; their control, named apart, returns
1047 throughout. p07 (`fn __closure_0` beside a lifted closure) is Y003 since its third. Measured
2026-11-22 on CLI debug builds of car C7's head and of car C8's first and third commits, and again
2026-11-26 with car C8 moved onto `main` after car C7 merged.

---

## Two notes from C7's last review: T285's sides render alike; a generic unit call is a value — OPEN

**Status:** Open, two notes (C7's last review, its N1 and N2), pre-existing. N2 is pinned by
`known_gap_a_generic_call_that_returns_unit_is_a_value` in
`crates/sigil-runtime/tests/construct_slot_width.rs`, written to fail on the day the generic and
plain forms agree; N1 is registered by reading. Owner: `sigil-compiler` type checker (T285's message
in `type_check/types.rs`; the unit-value check behind T073). Review point: with any change to T285's
wording, or to how a call's unit result is checked.

**N1:** T285 renders each side's type arguments, and two sides that differ can render alike: a
generic's instance at the unit type beside one at a record named `unit` reads "it is bound to type
arguments (unit) and asked for (unit)". The refusal is right; the message does not say what differs.

**N2:** a generic call that returns unit is accepted as a value, bound by `let` or as a record
field's value (`let u = nothing(1);`, `Bx { v: nothing(1), .. }` with `fn nothing<T>(x: T) { }`),
where the same call to a plain function is refused (T073). The record-instance route of the entry
above rests on it.

---

## Two functions the table keeps apart can spell one wasm export — OPEN

**Status:** Open, pre-existing on `main`: a right program is refused by an internal code.
Registered 2026-11-26 by car C8's survey of the places a name is filed (the entry "One spelling,
two functions or two layouts", above), and measured by C8's first review (its S2), on `main` and at
the car's head, for two modules' instances of one generic: where their exports share a name, the
formal projection refuses the module first, with the internal I013 ("invalid occurrence
declaration envelope: RootContract"), before any engine loads it. Fail-closed: no body runs, and
no wrong value is read. Pinned by `known_gap_two_modules_instances_of_one_generic_spell_one_export`
in `crates/sigil-runtime/tests/construct_slot_width.rs`, written to fail on the day such a program
compiles. Owner: `sigil-compiler` (each function's export name, built beside its name in
`type_check/mod.rs`, for a method in `type_check/expressions/methods.rs` and for a generic instance
in `type_check/expressions/calls.rs`; the export section in `wasm.rs`). Review point: before any
claim that a program whose names are distinct compiles.

**Vector:** the lowering's function table files a function by its name (`{module}::{fn}`, a
method's mangled name, a generic instance's `{definer}::{mangled}`, `{module}::{actor}::{message}`),
which car C8 checks (Y003), but its export is spelled apart from that name: `{module}__{fn}`, the
method's mangled name, a generic instance's mangled name without its module, `{actor}__{message}`
and `{actor}__init`. Measured: two modules' `pub fn pick<T>`, both called at `i64`, are filed
`la::pick__i64` and `lb::pick__i64` and both export `pick__i64`, so an ordinary program, 1047
meant, is I013 (a01); one module's instance alone returns 1040, as does a generic in the tool
module. By reading, not probed: a function name and a module name may hold `__` (T271 reserves it
in type names only), so `a__b::c` and `a::b__c` both export as `a__b__c`; and an actor's handler
and init leave out the actor's module, so two modules' actors of one name, or an actor named like a
module beside that module's function named like one of its messages, can spell one export (actors
are outside this car's limits).

**What closes it:** export names spelled from the name the function table files (a generic
instance's with its definer's module), which car C8 keeps one function's, or a refusal with an
ordinary code where the export section is built when two exports would share a name.

---

## A type's bare name is its identity across modules — OPEN

**Status:** Open (High), pre-existing on `main`, neither opened nor widened by car C8. Found
2026-11-26 by C8's first review (its B1; the hub's row TN-1). Pinned by
`known_gap_a_types_bare_name_is_its_identity_across_modules` in
`crates/sigil-runtime/tests/construct_slot_width.rs`, written to fail on the day the two are told
apart. Owner: `sigil-compiler` type checker (the type universe, `type_check/universe.rs`, which
files records and enums by their bare names). Review point: before any claim that a type a module
declares is the type its uses mean.

**Vector:** module `lib` declares `enum P` and `pub fn rd(e: P)`; module `tool` declares `record P`
and passes one to `lib::rd`. The universe holds one `P`, so the call type-checks, and `rd` reads the
record at the enum's layout: it returns 4466765992840 where 1040 is meant (d13), and so does the
same pair at a generic `enum Bx<T>` beside a `record Bx<T>` (d15). In one module the pair is N002
(d13b); named apart it returns 1040 (d13c).

**What closes it:** types filed and looked up by their module-qualified names, or a refusal of two
types of one bare name in one program; both sized for the owner with car C8's report.

---

## A built-in helper is found by the last segment of a name — OPEN

**Status:** Open (High), pre-existing on `main`, neither opened nor widened by car C8. Found
2026-11-26 by C8's first review (its B2; the hub's row BH-1); recorded before only as "IR-05" in the
lookup's comment. Pinned by `known_gap_a_builtin_helper_is_found_by_the_last_segment_of_a_name` in
`crates/sigil-runtime/tests/construct_slot_width.rs`, written to fail on the day the helper is found
by identity. Owner: `sigil-compiler` lowering (`builtin_helper`, `air.rs`). Review point: before any
claim that the code a built-in form compiles to is the standard library's.

**Vector:** the lowering finds the function a built-in form compiles to (an f-string's `str_concat`
and `str_itoa`) by the last segment of a name in the function table, the first key in its sorted
order, so a user's function of that name in a module that sorts before the standard one answers for
it, called or not, private or public. `f"ab{k}"` with `k = 12` is 4 bytes long; a public
`str_concat` in a module `aaa` (d05) or a private one in a module `lib` (d05b) makes it 29, the
user's string's length, and a private `str_itoa` in `lib` 16 (d05e). In the tool module, which
sorts after the standard one, the standard helper is found and it returns 4 (d05d). Car C8's check
of the function table (Y003) does not reach it: the two functions' full names differ.

**What closes it:** the helper looked up by its standard module's full name, or the names reserved;
sized for the owner with car C8's report.

---

## A generic that called itself at a growing instance overflowed the checker's stack — CLOSED (car C7, 2026-11-17)

**Status:** Closed by car C7's second commit (remediation defect SO-1, High; IR-03's class: a
compile whose cost the program sets). Found 2026-11-16 in C6's last review (its B2); pre-existing,
measured the same on `main` (`a1083a19`) and at C6. Pinned by
`a_generic_growing_its_instance_ends_with_t151_on_a_one_mib_caller_stack` in
`crates/sigil-compiler/tests/frontend_work_limits.rs`, which compiles each program in a killable
subprocess on a 1 MiB caller thread, so an overflow is a test failure and not a crashed runner.
Owner: `sigil-compiler` type checker (`check_collecting` in `type_check/mod.rs`, and the instance
entries in `type_check/expressions/calls.rs` and `methods.rs`). Review point: before any change to
where the type checker runs, or to its instance entries.

**Vector (before the fix):** a generic that calls itself at a growing instance is checked instance
inside instance, each body inside its caller's, until the depth limit (`MAX_MONOMORPH_DEPTH`, 64)
refuses it with T151. Each level costs the stack frames of the blocks around the call, so with the
call a few blocks deep the stack ran out first and the process ended by a signal where T151 was
meant:

```sigil
fn f<T>(x: T, n: i64) -> i64 { if n > 0 { if n > 0 { if n > 0 { if n > 0 { return f(Option::Some(x), n); } } } } return 0; }
// in tool_main:
let k: i64 = 1;
return f(k, 1);
```

That program has the call 4 blocks deep; the second witness is the same program with the call 32
blocks deep. Both ended the debug CLI by signal 6 at the default 8 MiB stack, on `main` and at C6;
the release CLI on `main` gave T151 for the 4-block program and ended by signal 6 on the 32-block
one. The checker ran on its caller's stack (a CLI's main thread, a request worker's in sigil-mcp, a
test's thread), where the parser runs on a 64 MiB stack it provisions (`parser::on_stack_of`).

**The fix:** the checker runs on a 64 MiB stack it provisions (`check_collecting`), never on its
caller's, and the one `MonomorphTracker` is built there, recording where that stack begins. Each
instance entry (a free generic's call, a method's, an associated function's) refuses with T151,
with a message of its own ("generic instances nest deeper than the type checker's stack holds, at
depth N"), when less than a 16 MiB reserve is left; the costliest legal body the parser measured
fits 6,656 KB on the debug build. It fails closed: where the stack cannot be measured (a tracker
built off that stack, or a stack that grows up) the entry refuses. The one per-thread value the
checker's body touches, the single-pass counter a test reads (I16), is carried back to the
caller's thread.

**Measured (2026-11-17):** the witnesses, the two controls (the same growing recursion with the call
inside four nested call arguments and no type written in the body, and the plain growing recursion)
and the review's 46 depth programs end with a diagnostic on the debug CLI at the default 8 MiB stack
and with a 1 MiB main thread (`ulimit -s`), where C6's ended 8 of them by signal 6 at 8 MiB and 17
with 1 MiB, six written-type programs among the 17; every other answer is as at C6. The release CLI
does the same at 8 MiB and with 1 MiB; on `main` it ended two of them by signal 6 at 8 MiB (the
32-block witness, and the call inside 64 nested call arguments), and both are T151 now. sigil-mcp
answers each with a diagnostic and its worker stays up (a lookup sent after them is answered). The
test above runs on every lane (Linux, macOS and Windows, debug and release), so the Windows lane's 1
MiB main thread is covered by the checker's own stack by construction, not by the luck of a
program's frame sizes: no caller's stack is used, and none is measured. Since car C8's last commit
the written-type witnesses reach the same recursion (a written `Option<T>` passed on, with the call
4 and 32 blocks deep, inside 64 nested call arguments, or inside 4 and 32 nested closures): each is
T151 on the 1 MiB caller of the test above, whose rows they are since that commit, on the debug and
release CLIs at 8 MiB and with 1 MiB, and in sigil-mcp, whose worker answers the 32-closure program
and stays up.

**Its cost: the verdict at the edge depends on the build (C7's first review, its S2).** The bound is
measured, the stack an instance entry has left, so a program near it can be refused in one build and
not in another, whose frames differ. A recursion through an associated function or through a
method's own type parameter, the call 32 blocks deep, is refused by the reserve in a debug build
(T151) and by the depth limit first in a release build (T150, the method sites' depth code); and a
right program at the edge, twelve generics each calling the next from 100 nested method-call
arguments, is T151 in debug and returns its 1040 in release. Refusing is the fail-closed direction:
before the bound each of these ended the process by a signal on the CLI's default stack, and no
program is answered wrongly. What holds on every lane is pinned by
`the_stack_bound_is_measured_so_its_verdict_at_the_edge_depends_on_the_build` in the same file, on a
1 MiB caller: no signal, each recursion exactly T150 or exactly T151, the right program accepted or
exactly T151. Programs that reach the bound through a type their body writes, which car C8's last
commit made possible, answer the same way (C8's first review, its N5). Of 534 depth programs, 28
answered differently in a debug and a release build at that commit as the review measured it,
before its S1 fix. 25 were T151 on `main`'s debug build already: the edge above, 21 of them
accepted by the release build and 4 T150 there. The other 3 recurse through a type their body
writes (an impl method's `mimpl_32` and the generic-argument chains `gargchain_16` and
`gargchain_32`): on `main` that type stayed unresolved (T071 among their codes), and since that
commit they reach the bound, T151 in debug and T150 in release, so each is refused in both builds
and only its code depends on the build. None of the three writes a type parameter with type
arguments, so the S1 fix (`resolve_written_type`) does not reach them; the debug build answers all
28 at the car's head as at that commit (the sweep), and the release build was not re-run. A
deterministic nesting budget, whose verdict no build changes, is a design item for R1.

**What stays open (C7's first review, its N1).** The checker's own stack does not cover the passes
after it: they walk the tree on the caller's stack. With a 1 MiB stack (`ulimit -s 1024`) a deeply
nested program the checker passes can still end the debug CLI by a signal in one of them: 69 of the
review's 476 depth programs did at this car (a non-generic one among them, with 64 nested call
arguments), all 69 on `main` too (235 there), and none in release. Owner: `sigil-compiler` (the
passes after `check_collecting`). Review point: before any claim that no program can end a debug
build by a signal on a small stack.

---

## A turbofish on a record literal, a method call or a value path is not honoured — OPEN

**Status:** Open. Found 2026-11-16 in C6's last review (its S2); pre-existing, measured the same on
`main` (`a1083a19`) and at C6 (`12d6e891`); not the 2026-11-10 campaign's to fix. Pinned by
`known_gap_a_turbofish_on_a_record_literal_a_method_call_or_a_value_path` in
`crates/sigil-runtime/tests/construct_slot_width.rs`, which is written to fail when any of the
three is honoured. Owner: `sigil-compiler` type checker (where a record literal, a method call
with a receiver and a value path are typed). Review point: before any claim that a turbofish binds
what it names, outside a free generic function's call and an associated function's.

**Vector:** three spellings take a turbofish and do not hold the value to it (t1, t2 and t3 in
the review). A record literal's type arguments are never read: `let b = Bx::<bool> { val: 1040 };`
builds a `Bx<i64>`, and `0 - b.val` returns 1040, where the type written on the binding
(`let b: Bx<bool> = Bx { val: 1040 };`) is refused. A method call's are never read:
`r.id::<bool>(a)` with `a: i64`, on `fn id<U>(self: R0, u: U) -> U`, returns 1040, where a free
generic's `id::<bool>(a)` is refused. And a value path's is not honoured at a concrete type:
`let o = Option::None::<i64>;` is T071, where `let o: Option<i64> = Option::None;` reads back. A
free generic function's turbofish is honoured, and so is one on an associated function's segment
since car C5.

**What closes it:** each of the three reads its type arguments and holds the value to them, as a
free generic function's call does. The test above fails then.

---

## A bare type-parameter annotation is refused at a non-generic record or enum instance — OPEN

**Status:** Open (C6's last review, its N1). Measured at car C8's last commit (2026-11-26; first
2026-11-17, when the same change stood on car C7's head), which made a bare `T` annotation resolve
at every other instance (LA-1, the arity entry above); on `main` it was refused at every instance.
Pinned by `known_gap_a_bare_type_parameter_annotation_at_a_non_generic_record_or_enum_instance` in
`crates/sigil-runtime/tests/construct_slot_width.rs`, which is written to fail when the generic form
returns its twin's value. Owner: `sigil-compiler` type checker (`resolve_annotated_let_type` in
`type_check/statements.rs`). Review point: with any change to how a `let` annotation of a named type
is checked.

**Vector:** `let y: T = x;` (or `let mut y: T = z; y = x;`) in a generic body is T046 at an
instance where `T` is a non-generic record (`R2`) or a non-generic enum (`E`), where its concrete
twin, `let y: R2 = x;`, returns 1040. A `let` annotation of a non-generic named type is refused in
general ("non-generic record/named annotations are not supported on `let`"); the twin passes by
the check's shortcut, which compares the annotation's spelling with the value's type, and the
generic body's `T` spells differently, so its resolved `R2` meets the general refusal. Fail-closed:
refused, never a wrong value.

**What closes it:** the shortcut compares the resolved annotation with the value's type, not its
spelling; the test above fails then.

---

## Call order decides when a literal and a typed argument reach one generic's instance — OPEN

**Status:** Open (C6's last review, its N2). Measured at car C8's last commit (2026-11-26; first
2026-11-17, when the same change stood on car C7's head); it arises with that commit's written-type
substitution (both orders were T046 before it). Pinned by
`known_gap_call_order_decides_when_a_literal_and_a_typed_argument_share_an_instance` in
`crates/sigil-runtime/tests/construct_slot_width.rs`, which is written to fail when the order stops
deciding. Owner: `sigil-compiler` type checker (`written_type_subst` in `type_check/resolve.rs`, and
the instance key, `mangle_type`'s integer-literal arm, in `air.rs`). Review point: with any change
to how an integer literal's type binds a type parameter or keys an instance.

**Vector:** an integer literal's instance shares `i64`'s key (a literal's type mangles as `i64`),
but a type the body writes takes only the instance's fully determined bindings, and a literal's
type is not one. So with `fn id<T>(x: T) -> T { let y: T = x; return y; }` and `a: i64`,
`id(a); id(1040)` checks the body at `i64` first and returns 2080, where `id(1040); id(a)` checks it
at the literal first, leaves `let y: T = x;` unresolved and is T046 (hunt's u11 and u12 in the
review). Neither order reads a wrong value: one runs right, the other is refused.

**What closes it:** a literal's binding written as its default type before the body is checked, or
an instance key that tells a literal's binding from `i64`'s; the test above fails then.

---

## An impl function's `where` refinement is dropped — OPEN

**Status:** Open. Found 2026-11-15 in C5's first review (its S2); pre-existing, measured the same
at C5's base (`77853e94`) and at its heads. Outside the argument check car C5 fixed, so not fixed
there; recorded for R1. Pinned by `known_gap_impl_function_where_refinement_is_dropped` in
`crates/sigil-runtime/tests/construct_slot_width.rs`, which is written to fail when the gap is
closed. Owner: `sigil-compiler` (the v2 obligation pass in `check_with_warnings`, which discharges
a free function's `where` clause at its calls, T224 and T211). Review point: before any claim that
a `where` clause holds on an impl function, at its calls or in its body.

**Vector:** an impl function's `where` clause is neither discharged at its calls nor a fact in its
body:

```sigil
record R { n: i64 }
impl R { fn need_positive(x: i64) where x > 0 -> i64 { return x; } }
// in tool_main:
return 0 - R::need_positive(0);   // compiles and runs; a free `need_positive(0)` is T224
```

`R::need_positive(input_len)` compiles where the free twin is T211, and a method with a receiver
(`r.need_positive(0)`) compiles too. In the body the clause is no fact: an impl function passing
its own `x` to a free `fn free_positive(x: i64) where x > 0` is T211, although its own clause says
`x > 0`.

**What closes it:** an impl function's and a method's `where` clause treated as a free function's
is: discharged at each call and a fact in the body; the test above fails then.

---

## An integer pattern on a `u256` scrutinee passes the type check — OPEN

**Status:** Open. Found 2026-11-11 in L1's second review; pre-existing, measured on `f401e30a`.
The backend refuses it since IR-01 e, pinned by
`literal_or_range_arm_on_a_u256_scrutinee_is_refused` in
`crates/sigil-compiler/tests/u256_primitive.rs`. Owner: `sigil-compiler` type checker
(`int_literal_fits` in `type_check/resolve.rs`, as the pattern check uses it; lane C in the
2026-11-10 remediation). Review point: with any change to that fit check, and before `u256`
gains a pattern lowering.

**Vector:** `int_literal_fits` admits a non-negative literal into `u256` context
(`Type::U256 => n >= 0`, for `let balance: u256 = 0;`), and the pattern check behind T081
reaches it through `type_compatible`, so it admits any non-negative integer literal pattern on a
`u256` scrutinee. Nothing lowers a `u256` pattern: the arm's test compares the scrutinee, a
pointer to its 32-byte cell, with the literal at its `i64` default. T282 fences the same
backstop for a `str` or `bool` range bound (`type_check/statements.rs`), not for this.

```sigil
fn c(b: u256) -> i64 { match b { 5 => { return 1; }, _ => { return 0; } } }
```

On `f401e30a` this passed `check` and its module failed validation when run ("failed to
compile: wasm[0]::function[8]"), and a range arm (`0..=9 =>`) panicked the emitter
(`wasm.rs:2820`). Since IR-01 e the backend refuses each comparison (Y002, one per bound for a
range), so no module is emitted. What stays open is the checker's side: the program is refused
at code generation instead of at the pattern with a type error. `if b == u256_from_i64(5)` is
the spelling that works.

---

## A `match` on an `Ok`/`Err` shortcut runs the other arm — CLOSED

**Status:** Closed 2026-11-10 (LT-01) in `sigil-compiler` (`lower_result_ctor` in `air.rs`,
`ResultTry` in `wasm.rs`). Found 2026-10-04 while testing SR-032. Pinned by
`result_shortcut_match_runs_its_own_arm` and `result_constructors_and_readers_agree_on_the_tag` in
`crates/sigil-runtime/tests/construct_slot_width.rs`, and by `result_tags_are_the_variant_indices`
in `wasm.rs`. The shortcut's payload typing, the other half of this entry as it was found, is
closed in the next entry (remediation defect ST-1).

**Vector:** `Ok(..)` and `Err(..)` parsed to a shortcut that lowered to a record `{ is_ok, value }`
with `is_ok = 1` for `Ok`, which `?` (`ResultTry`) read that way. A `match` reads offset 0 as the
stdlib enum's variant index, where `Ok` is 0, so it ran the other arm:

```sigil
let r: Result<i32, i64> = Ok(3);
match r { Ok(v) => { return 100 + v.as_i64(); }, Err(e) => { return 200 + e; } }
```

returned 203, and `Err(4)` returned 104. The stdlib methods, whose bodies are `match`es, did the
same (`Err(4).unwrap_or(7)` returned 4, the error as the value). `?` misread the other spelling:
it propagated `Result::Ok(3)` as an error and unwrapped `Result::Err(4)` as the value 4. Every
`Result` now carries its variant index as its tag (`RESULT_OK_TAG` = 0, `RESULT_ERR_TAG` = 1, the
stdlib declaration order): the shortcut stores it, `?` reads it, and `?` unwraps only a value
tagged `Ok`.

---

## The `Ok`/`Err` shortcut typed its payload without its slot — CLOSED

**Status:** Closed 2026-11-12 (remediation defect ST-1) in `sigil-compiler/type_check`
(`check_result_ctor_expr`; `narrows_literal_type` for a `Result` typed before its slot; and, since
the car's first review, `fills_unknown_part` for a value written into a part such a `Result` leaves
unknown). Found 2026-10-04 with the entry above, and measured on its own 2026-11-10 once the tag
was fixed. Pinned by `result_shortcut_payload_takes_its_slot`,
`literal_typed_result_binding_is_rejected_wherever_it_is_narrowed` and
`a_value_written_into_a_part_its_place_leaves_unknown_is_refused` in
`crates/sigil-runtime/tests/construct_slot_width.rs`, and by
`tests/compile/result_shortcut_payload_slot.sigil` in the parity manifest. Owner: `sigil-compiler`
type checker. Review point: any change to the shortcut's typing, to the enum path's payload
typing it now shares, to SR-032's per-value rule, or to where a value is written into a place.

**Vector:** the shortcut inferred its payload with no expected type, the SR-032 class. A scalar
payload came out right: one that did not fit the slot was refused (T049), and one that fit was
stored at its `i64` default and read back from the low bytes of the same offset. A compound one
did not: a tuple literal was laid out at its own element types while a `match` reads the slot's,

```sigil
fn mk() -> Result<(i32, i64), i64> { return Ok((1, 40)); }
```

so `let (a, b)` on the `Ok` payload read `b` as `40 << 32` (the program returned 171798692840),
where `Result::Ok((1, 40))` reads back 1040. An array payload (`Ok([1, 40])` for a `[i32; 2]`, read
as 1000), an `Err` payload, one nested in `Some(..)` or in another `Ok(..)`, and one read through `?`
or `unwrap_or` did the same. The car's first review found the same root one step further out, in
both spellings and on `main` in the `Result::` spelling: a `Result` bound with one half unknown
and then written into (`let mut r = Err(5); if c { r = Ok((1, 40)); } return r;` read
171798692840; an array payload 1000, a `u256` one 5, a value passed through `?` 0), and an
unannotated array, a generic call, a generic record's field and a generic enum's payload whose
later part filled the part an earlier one left unknown, and a generic method's argument whose
parameter type the receiver's unknown part bound (`b.put(Ok((1, 40)))` for `b` built from
`Box1 { v: Err(5) }`).

**Fix:** the shortcut takes its payload's slot from the expected `Result` through the enum path's
`expected_enum_instance` and pins the payload with `infer_arg_with_expected`, as the
`Result::Ok(..)` spelling's payload is, so the two spellings lay a payload out alike; its other
half takes the instance's argument, as a parameter of the enum path's construct that no payload
binds does. Where no expected instance is in view (an unannotated `let`, a generic slot) the payload
is typed by its own value, as the enum path's is, and the other half is a part left unknown. Two
rules meet such a `Result`, in either spelling. SR-032's per-value rule, which exempted a `Result`
while the shortcut ignored its slot, meets a literal-typed one where it is narrowed into a slot:
the site's own code (T049, T041, T071), where it read the second part of `(1, 40)` as `40 << 32`.
A value written into the part it leaves unknown is refused where it is written
(`fills_unknown_part`): an assignment is T045, as `Option`'s bare `None` is refused there, an
array literal's later element T140, and a generic part bound by an earlier part or a method's
argument whose parameter type the receiver bound T071. A `Result`
that nothing writes into is read as before, since its unknown part holds no value: `let r =
Err(5); return r;` still compiles and reads 999.

---

## A bare unit variant several enums declare resolved to a random enum — CLOSED

**Status:** Closed. Found 2026-10-04 in SR-032's second review. Pinned by
`ambiguous_bare_unit_variant_takes_the_slot_enum` in
`crates/sigil-runtime/tests/construct_slot_width.rs`. Owner: `sigil-compiler` type checker
(`infer_path_expr`).

**Vector:** a bare unit variant (`Q`, with no parentheses) took the first declaring enum in
`universe.enums` order, which is a `HashMap`'s. With `enum E1 { P, Q }` and `enum E2 { Q, R }`,
`let e: E2 = Q;` compiled or failed (T046) from run to run. It now takes the enum its slot names,
as a payload variant does (`classify_variant_callee`), and is T236 when no slot chooses. The
self-hosted checker still rejects such a variant (T060) where production now accepts it: the SHP
gate counts that a refusal, not a divergence, and no corpus program holds the shape.

---

## `ct_lt` misordered an 8-byte pair whose difference did not fit in an i64 — CLOSED

**Status:** Closed 2026-10-04 in `sigil-compiler` (`wasm.rs`, the `IntrinsicCtLt` sequences, with
the order carried in AIR) and in the self-hosted emitter that mirrors it. Found the same day while
fixing the narrow `ct_*` operand miscompile (T075).

**Vector (measured with `sigil forge` on main at `77b85c2`):** `ct_lt(a, b)` lowered to
`((a - b) >> 63) & 1` over i64 locals, the sign bit of the WRAPPING difference. That is the signed
order of the pair only while the true difference fits in an i64, and a `u64` operand was read as a
signed value:

- `ct_lt(i64::MIN, 1)` was false, and `ct_lt(i64::MAX, -1)` was true;
- on `u64` operands, `ct_lt(2^63, 0)` was true.

So a constant-time bound written as `ct_lt(index, limit)` on a `u64` the caller controls could pass
a value of 2^63 or more. The sequence was constant-time; only its answer was wrong.

**Fix:** `ct_lt` takes the sign bit (`>> 63`, a constant shift) of an overflow-safe word (Hacker's
Delight §2-12): `(a - b) ^ ((a ^ b) & ((a - b) ^ a))` for two `i64`, the signed order, and
`(!a & b) | ((!a | b) & (a - b))` for two `u64`, the unsigned order. The type checker gives both
operands one signedness (`unify_ct_lt_operands` in `type_check/expressions/intrinsics.rs`): an
integer literal beside a `u64` is checked as a `u64`, as the type checker checks it beside `<` (so
a negative literal there is `T075`), and one `i64` beside one `u64` is rejected with `T075`, since
that pair has no single order. The order travels in AIR
(`AirStmt::IntrinsicCtLt`'s `unsigned`), never from the operand locals' types: an un-annotated
literal binding keeps an `i64` local where its use checks as a `u64`. Each sequence is still ALU
ops on locals with a constant shift amount, and `taint_ct_audit.rs` scans both. The self-hosted
emitter emits the same two sequences, with one seed succession. It refuses a mixed pair, an integer
literal beside a `u64` included, rather than pick an order.

**Pinned by:**
- `ct_lt_orders_every_i64_pair_at_the_extremes` and `ct_lt_orders_every_u64_pair_at_the_extremes`
  in `crates/sigil-runtime/tests/int_convert.rs`: every ordered pair of a set that holds both ends
  of the type and the values on each side of its sign boundary, against Rust's `<`;
- `ct_lt_orders_a_literal_beside_a_u64_by_unsigned_value` (same file): a literal and an
  un-annotated literal binding beside a `u64`;
- `ct_lt_orders_an_i32_widened_to_u64_by_its_unsigned_bits` (same file): an `i32` widened with
  `.as_u64()` is a `u64` and orders by its unsigned bits, which the `T075` hint for a 4-byte
  operand warns of;
- `ct_lt_refuses_a_mixed_signedness_pair_and_a_conversion_admits_it` and
  `ct_lt_refuses_a_negative_literal_beside_a_u64` in
  `crates/sigil-compiler/tests/taint_constant_time_phase_b.rs`;
- `shp1_fences_hold_on_the_committed_seed` and
  `shp1_mixed_signedness_ct_lt_is_rejected_by_production_and_refused_by_the_seed` in
  `crates/sigil-runtime/tests/selfhost_backend_parity.rs`.

Run against the compiler before the fix, the four `int_convert.rs` tests fail: the `i64` matrix on
`(i64::MIN, 1)`, the `u64` matrix on `(0, 2^63 + 1)`, the literal test, and the widened `i32` on
`(-1, 1)`. The first three replace
`known_gap_ct_lt_misorders_a_pair_whose_difference_overflows`, which pinned the gap as it stood.

---

## An un-annotated literal binding keeps an `i64` local where its use checks as another type — OPEN

**Status:** Open (attack surface), pre-existing, beside a `u64`; closed where a use checks it as an
`i32` (the second bullet below). Found 2026-10-04 while fixing `ct_lt` (the entry above), whose fix
carries the order in AIR for this reason; measured with `sigil forge` on that branch. Pinned as it
stands by `known_gap_literal_binding_beside_a_u64_takes_signed_arithmetic` in
`crates/sigil-runtime/tests/int_convert.rs`, written to FAIL when the gap is closed for any of its
shapes. Owner: `sigil-compiler` (PIL literal resolution, AIR lowering). Review point: before any
claim that `u64` arithmetic is exact, and with any change to literal defaulting or to how the
emitter picks an operator's signedness or width.

**Vector:** a binding of an un-annotated literal, by `let n = 5;` or by a tuple pattern
(`let (a, b) = (5, 6);`), checks as the type each use gives it: beside a `u64` it is a `u64`
(`infer_binary_expr` gives an integer-literal operand the other operand's type). But the binding's
local keeps the default `i64`, and the emitter takes a binary operator's signedness and width from
its left operand's local (`function.var_type(*lhs)` in `wasm.rs`). So:

- beside a `u64`, `<`, `<=`, `>`, `>=`, `/`, `%` and `>>` each give the signed answer. With
  `let five = 5;`, `let ten = 10;`, `let all_ones = 0 - 1;`, `one: u64` and `max` the `u64`
  2^64 - 1: `five < max` is false, `five > max` is true, `ten / max` is not 0, `ten % max` is 0,
  and `let s: u64 = all_ones >> one;` keeps the sign bit. A tuple-pattern binding gives the same
  `<`. The literal itself (`5 < max`), an annotated binding (`let five: u64 = 5;`) and
  `ct_lt(five, max)` give the unsigned answers.
- where a use checks it as an `i32` (assigned to one, beside an `i32` operand on either side as in
  `x + n` or `x == n`, or passed to an `i32` parameter), the binding's `i64` local met an `i32`
  one, and the module did not validate: wasmtime refused it before it ran, but the checker had
  accepted the program. **Closed** by SR-032 (the construct-slot entry above): a value typed by an
  integer literal before its slot was known is rejected wherever a 4-byte slot would narrow it,
  with the site's own code (T041 for a `let`, T054 or T055 beside an `i32` operand, T071 for an
  argument). `literal_binding_used_as_an_i32_is_rejected_at_the_use` in `int_convert.rs` pins
  each of these five uses, for a `let` binding and a tuple-pattern one, beside an annotated twin
  whose module validates. It replaces
  `known_gap_literal_binding_used_as_an_i32_builds_an_invalid_module`, which pinned the gap as it
  stood.

**What bounds it:** only a binding of an un-annotated literal, beside a `u64`, and only on the
left of a binary operator: on the right its bits are the same in either local, and the left
operand picks the order. A use that would narrow it to a 4-byte slot is rejected (above). Every
annotated binding, every literal operand and every `ct_lt` call gets the checked type.

**Fix direction:** give each use whose checked type differs from the local's that type: copy the
binding into a fresh local of its checked type at such a use (as `index_for_bounds_check` does for
a bounds-check index), or give the binding its use type when all its uses agree. It changes bytes
wherever such a binding is used, so it needs its own parity-manifest measurement and a self-hosted
mirror under the keep-up policy.

---

## A narrowing's refinement reaches a binding that shadows its name — CLOSED by DBC-0a (2026-10-14)

**Status:** Closed. Found 2026-10-06 while fixing SR-035; pre-existing, measured the same on `main`
(`d7ac39a`). Every binding site now writes an entry for its name into the innermost
`pattern_refinement_stack` frame — the bound value's facts, or an empty one — and `check_block`
keeps a frame per block, so `lookup_pattern_refinement` stops at the innermost binding and an outer
name's facts never reach a binding that shadows it (the design-by-contract spec's DBC0-1). Pinned
as exact refusals (T211) by `narrowing_stops_at_a_binding_that_shadows_its_name` in
`crates/sigil-runtime/tests/instance_body_context.rs` (a `let`, a `match` binding, a closure
parameter), `narrowing_fact_stops_at_a_binding_that_shadows_its_name` and
`refined_parameter_fact_stops_at_a_binding_that_shadows_it` in
`crates/sigil-compiler/tests/refinement_fact_lifetime.rs`, and `z3_corpus` fixtures 104 and 105.
The second DBC-0a review found two binding sites the rule had missed, closed the same day: a
tuple `let`, whose desugar wrote its entries into a frame the nested block had already popped
(the tuple forms of the two `refinement_fact_lifetime` tests above), and a binding that reuses
the name of an outer `let mut` (a `let`, a tuple binding, a `match` binding, an iterator loop
variable), which T042's by-name mutable set still lets the scope assign while its entry said
immutable, so a narrowing on it or the refined value it was bound to survived the assignment
(`a_binding_that_reuses_an_assignable_name_carries_no_fact`). An entry is now mutable wherever
the name is assignable. Soundness row: SR-037 in `docs/RESIDUAL_RISKS.md`, Closed once the entry
below closed the field store. The vector, as found:

**Vector:** `if x > 0 { .. }` pushes a frame that refines the NAME `x`, and every lookup of a
local named `x` inside the arm finds it, whatever binding the name denotes there. A `let x` in the
arm, a `match` arm's binding `Some(x)`, a closure's parameter `x` and a loop variable `x` (`for x
in arr`, or a range loop that pushes no frame of its own: one whose start is not the literal `0`,
or whose end is not a constant) each shadow the narrowed `x` with a value that has no such fact,
and the frame still discharges a refined call: with `fn validate(x: i64) where x > 0`,
`if x > 0 { let x: i64 = 0 - 7; validate(x) }` compiles and runs `validate` with -7 (each of the
first three forms returns -7 through `validate`; `for x in arr` over `[-7, -7]` runs it with -7,
`for x in 0-9..0-7` with -9 and -8, and `for x in 0..n` with 0). SR-035 stopped the same frame
from reaching a different function's body (an instance first created inside the arm), and made a
range loop's own fact and frame refuse every rebinding in the loop body, expressions included;
within one function body, a binding that shadows an `if` or `match` narrowing is the open part. A
fix shadows the name in the current frame wherever a binding enters scope (`let`, a pattern, a
closure parameter, a loop variable), so that its lookup finds no fact.


**The same frame carries a refined parameter.** `check_function_block` pushes each refined
parameter's clauses as a frame keyed by the parameter's name, so a `let` that shadows a refined
parameter inherits its predicate: inside `fn relay(x: i64) where x > 0`, `let x: i64 = 0;
need_positive(x)` compiles (the design-by-contract spec's probe P13). Pinned by
`known_gap_refined_parameter_reaches_a_binding_that_shadows_it` in
`crates/sigil-compiler/tests/refinement_fact_lifetime.rs`, beside a twin that binds a new name and is
refused with T211 — now `refined_parameter_fact_stops_at_a_binding_that_shadows_it`, refusing both. The
fix above closed it too.

---

## A refinement fact outlives a field store — CLOSED by DBC-0b (2026-10-14; the assignment forms by DBC-0a the same day)

**Status:** Closed (soundness row SR-037 in `docs/RESIDUAL_RISKS.md`, Closed; tracked in #832).
Measured 2026-09-22 by the design-by-contract spec (draft PR #761, section 3.1,
probes P4, P8, P10 and P11) and re-measured 2026-10-08 on `main` (`e3a33349`): each form below
compiled with no diagnostic, and with the solver was certified `solver_verified: true` (Z3 4.16.0);
its twin, the same call with no stale fact, is refused with T211 in both builds. The assignment
forms are closed: a `mut` binding carries no fact — a narrowing on it records nothing, and a
`let mut` of a refined value keeps nothing (DBC0-2) — so each is refused with T211 in both builds,
pinned by `refinement_fact_dies_with_its_mutable_binding` (beside
`an_immutable_binding_keeps_its_fact`, which shows the immutable forms still discharge) in
`crates/sigil-compiler/tests/refinement_fact_lifetime.rs` and by `z3_corpus` fixtures 101–103. The
same holds for a binding whose name the scope may still assign (an immutable binding that reuses
an outer `let mut`'s name: `a_binding_that_reuses_an_assignable_name_carries_no_fact`) and for an
actor state field the body may write (a `mut` field in a handler, any field in `init`:
`an_assignable_state_field_carries_no_fact`), both found by the second DBC-0a review. The
field store is closed by DBC-0b: every store into a refined record's field carries the
construction site's obligation, keyed on the place's record type, pinned in the same file by
`a_field_store_is_a_refinement_sink` (a local's field, a nested field, an array element's field,
a place reached through a `&mut` borrow, a store through an `@Mut` parameter) and
`a_store_into_a_state_fields_record_is_a_refinement_sink` (T210 in both builds since DBC-1b), `a_field_store_without_a_fact_for_the_clause_is_refused`
(T211 for a value with no fact, a value computed from the field and a compound store; T215 for a
narrowed value with a weaker bound) and `a_store_into_a_cross_field_clauses_field_is_refused`
(T216, either side), each beside the store that keeps the invariant, and by `z3_corpus` fixtures
106–110. Owner: `sigil-compiler` type checker (`type_check`, which records the facts, and
`type_check_v2`, which collects the obligations). Review point: closed; a store site added to the
typed AST without its obligation reopens it.

**Vector:** with `fn need_positive(x: i64) where x > 0`:

- **An assignment does not end a fact — CLOSED.** A fact was recorded for a NAME: a narrowing's
  frame (`if y > 0`), or the refinement a `let` carries from a refined return (`let mut p = pos()`
  with `fn pos() -> i64 where @ > 0`). An assignment to the name gave it a new value and left the
  fact in place: `let mut y = input; if y > 0 { y = 0; need_positive(y) }`; the same narrowing across a
  loop back-edge, `if y > 0 { while y > -5 { need_positive(y); y = y - 1; } }`, which calls
  `need_positive` with 0 to -4 on the later iterations; and `let mut p = pos(); p = 0 - 3;
  need_positive(p)`. The in-code note `V4-W4S10` (`type_check/statements.rs`) described only the
  first form; it now records the rule that closed all three.
- **A field store is not a refinement sink — CLOSED.** A read of a refined record's field takes its
  fact from the record TYPE (`compute_field_access_refinement` reads `record_refinements`), and the
  obligation collector never looked at an assignment's target, so `let mut i = Index { value: 200 };
  i.value = 5; need_big(i.value)` compiled with `record Index { value: i64 } where value > 100` and
  `fn need_big(x: i64) where x > 100`. The broken invariant then held for every later read of the
  field, in any function, while whole-record construction and reassignment were sinks (z3-corpus
  #27). The collector now walks every statement of every typed function body (nested and
  expression-borne blocks included) and gives a store into a refined record's field the
  construction site's dispatch: a literal is a `LiteralFits` obligation, a value with a fact a
  subsumption obligation, a value with no fact or a compound store a T211 refusal; a store into a
  field a cross-field or `length()` clause joins to a sibling is refused with T216, because the
  sibling's current value is not tracked.

A binding that shadows a narrowing or a refined parameter was the entry above, closed by the same
change. Keying facts by binding (the spec's DBC-0a) ended a fact at an assignment; the field store
got its own sink (the spec's DBC0-3, DBC-0b): the store is checked against the record's `where`
clause as construction is.

## `@SecretCT` could label no buffer — CLOSED by M6 ADDRESS LABEL (2026-10-29)

**Status:** Closed at the taint pass (`taint_check.rs`, `address_label`, `reads_typed_memory`) and
in the formal projection (`formal.rs`: `AirDynamicBase`, the CT-source class on every producer of a
`@SecretCT`-contracted value). Measured 2026-10-29 against main `795bbb38` with `sigil check
--json`, each shape in a plain module:

- RAW BUFFERS, the taint pass. `lookup` folds a pointer local's region taint into its label (what
  makes the returned-pointer sink see a stored secret, claim 53), and CT006 and a `let`'s
  declared-label checks read that conflated label as the pointer's ADDRESS. `store8(buf, s);
  store8(buf + 1, s)` with `s: i64 @SecretCT` was `{T025}` at the second store; `let q: i64
  @Public = buf + 1` after the first store was `{T001, T025}`; `vec_store` twice `{T025}`; the
  read-back `let x: i64 @SecretCT = load8(buf)` `{T025}`. Every intrinsic result also took the
  typed-read floor, so after any `@SecretCT` raw store a fresh `alloc` was a `@SecretCT` pointer
  (`{T001}` at its binding, `{T025}` at the next store through it) and `ct_eq` over two @Public
  values was `@SecretCT` (`{T001}` at a @Public binding). Now `address_label` reads a pointer's
  BITS for exactly those two questions and everything else keeps the conflated label (a public
  copy of the pointer still carries its buffer's contents to the sink: `{T001}`), and the
  memory-free intrinsics (`alloc`, `ct_eq`/`ct_select`/`ct_lt`, a width conversion, a trap) are
  not typed reads. A pointer whose bits are `@SecretCT` is still `{T025}`: a secret-derived
  address, a `@SecretCT`-declared pointer, a `ct_select` by a `@SecretCT` condition, a
  `@SecretCT` pointer parameter dereferenced. The call boundary is unchanged: a buffer holding a
  `@SecretCT` byte cannot be passed to a `@Public` pointer parameter (`{T001}`), so a raw buffer is
  labeled within a function and a buffer that crosses functions is a typed array.
- TYPED ARRAYS, the formal projection. `let a: [i64; 4] @SecretCT = [s, s, s, s]; return a[1]`
  was `{I013}` detail 25: the projection selected the base of every `LoadDynamic`/`StoreDynamic`
  for the T025 class, so the kernel read the array's payload label as its address — while a
  record's fixed-offset field had carried an empty window all along. `AirDynamicBase::Aggregate`
  keeps the class explicit with an empty window (the T024 class selects the index) and
  `RawBuffer` keeps the selection for `vec_load`/`vec_store`, whose base is an integer pointer. A
  `@SecretCT` slice bound is CT005 (`{T024}`) at the taint pass now — the kernel's withdrawn
  selection had been the only refusal of `let sl: &[i64] @SecretCT = &a[s..]; sl[0]` — and the
  kernel still refuses that shape on its own, since the bounds checks branch on the bound.
- LOOPS AND PRODUCERS, the formal projection. `let mut acc: i64 @SecretCT = s; while i < 4 { acc
  = acc + 3; i += 1; }` was `{I013}` detail 8, a malformed record: the kernel asks every scalar,
  aggregate or projection into a `@SecretCT`-contracted value for the CT-source class
  (`semanticInstructionNeedsCtSource`) and the projection queued it for assignments only — a
  phi, a width conversion (`let y: i64 @SecretCT = x.as_i64()`, detail 8 too) and a borrow
  carried none. Now every such producer carries it, and a plain `@Secret` source merging into
  the loop-carried local is the kernel's CT016 (`{I013}` detail 30; the taint pass checks CT016
  at declarations, returns and arguments, not at an assignment — a worse message, not an
  accept).

Owner: the constant-time spec (`docs/specs/secret-ct.md` §3 and §3.1). Review point: any change
to `address_label`, `value_bits`, `reads_typed_memory`, `AirDynamicBase` or the CT-source
queuing in `project_semantic_statement`; a new producer of a `@SecretCT`-contracted value must
carry the class, and a new intrinsic must say whether it reads memory.

**Pinned by** (exact code sets): the M6 ADDRESS LABEL section of
`crates/sigil-compiler/tests/taint_heap_floor.rs` —
`second_store_through_a_buffer_holding_a_secret_ct_byte_is_clean`,
`public_copy_of_a_pointer_after_a_secret_ct_store_is_clean_and_stored_through`,
`pointer_rebound_after_a_secret_ct_store_is_clean_and_stored_through`,
`secret_ct_byte_read_back_through_its_buffer_is_secret_ct_and_clean`,
`limbs_stored_through_loop_rebound_pointers_are_clean`,
`vec_store_twice_into_a_buffer_holding_a_secret_ct_element_is_clean`,
`pointer_selected_by_a_public_condition_over_secret_ct_buffers_is_clean`,
`fresh_alloc_after_a_secret_ct_store_is_a_usable_address`,
`ct_eq_over_public_values_after_a_secret_ct_store_stays_public`,
`secret_ct_derived_address_is_t025`,
`pointer_declared_secret_ct_cannot_be_dereferenced_is_t025`,
`pointer_selected_by_a_secret_ct_condition_is_t025`,
`vec_load_at_a_secret_ct_derived_base_is_t025`,
`secret_ct_pointer_parameter_dereferenced_is_t025`,
`secret_ct_buffer_handed_to_a_public_pointer_parameter_is_the_call_boundary_is_t001`,
`public_copy_of_a_secret_buffers_pointer_still_carries_its_contents_to_the_sink_is_t001`,
`public_byte_at_a_secret_derived_address_still_floors_the_read_back_is_t001`,
`typed_length_read_after_a_secret_ct_raw_store_is_still_floored_is_t001`,
`let_binding_of_an_alloc_after_a_secret_raw_store_stays_clean`;
`crates/sigil-compiler/tests/taint_constant_time.rs` —
`ct005_slice_with_secret_ct_start_rejected`,
`ct005_slice_with_secret_ct_end_rejected`,
`ct005_slice_with_public_bounds_accepted`;
`crates/sigil-compiler/tests/formal_security.rs` —
`v9_reads_and_writes_a_secret_ct_array_at_proven_indices`,
`v9_accepts_a_secret_ct_local_carried_around_a_loop`,
`v9_accepts_a_secret_ct_width_conversion`,
`secret_source_assigned_into_a_secret_ct_loop_local_is_refused_by_the_kernel`.
Oracle-only: the self-hosted shadow keeps the conflated label at CT006 and at a `let`, floors
every intrinsic, and has no slice-bound rule (`docs/specs/sh-security-checkers.md`).

## A `@SecretCT` array indexed by a variable, or a `@SecretCT` slice indexed at all, is refused by the kernel's bounds-check trap — CLOSED for arrays (2026-10-29), OPEN for slices

**Status:** Arrays closed 2026-10-29 (M6 ADDRESS LABEL round 11); slices open. Measured on main
`795bbb38` and after round 10: `fn f(s: i64 @SecretCT, i: i64 @Public) -> i64 @SecretCT { let a:
[i64; 4] @SecretCT = [s, s, s, s]; return a[i]; }` was `{I013}` detail 30, as `let sl: &[i64]
@SecretCT = &a[2..6]; return sl[1]` over a `@SecretCT` array still is; a constant index proven in
bounds (`a[1]`, SC-2 elides the check) was accepted. The bounds check (`air.rs`,
`index_base_and_bounds`) loaded the length through the aggregate — a `LoadField` at offset 0 for an
array, the fat pointer's length for a slice — and the kernel labels that load with the aggregate's
payload label, so the check's `TrapIf` branched on a `@SecretCT` value (the raw-`@SecretCT` trap
rule, `semanticControlOperandAvoidsSecretCT`). **Arrays:** the check now reads a `[T; N]`'s length
as the constant `N` the type carries (`lower_slice_expr` always emitted it for a whole-array
borrow; the header at offset 0 still holds it for the for-in loop and `.len()`, so the layout is
unchanged), the trap is a public branch, and the read, the write and the indexed loop over limbs
verify — a constant-time loop no longer unrolls. A `@SecretCT` index is CT005 (`T024`) and a
for-in over a `@SecretCT` array is CT003 (`T022`), both at the taint pass, as before. The
production wasm of every array index the type check did not prove in bounds changed by one
instruction (the header `i32.load` is an `i32.const`: the parity manifest's `wasm_inner` digests
moved, no verdict or diagnostic did), and the self-hosted emitter mirrors the constant from the
binding's declared `[T; N]`, poisoning a receiver whose length it cannot see (claim 54; the seed
succession is the newest row of `seed/PROVENANCE.md`). **Slices:** a slice's length is dynamic — a
runtime value in the fat-pointer header — so every index into a `@SecretCT` slice still meets the
trap, public bounds or not; a per-field label on the slice header, or a public length witness, is
a kernel-model question. Owner: `air.rs`, `formal.rs` and `docs/specs/secret-ct.md` §3.1. Review
point: flip the slice pin to an accept when the kernel reads a slice's length as public.

**Pinned by** (exact):
`v9_reads_and_writes_a_secret_ct_array_at_a_variable_index`,
`secret_ct_array_indexed_by_a_secret_ct_variable_is_t024`,
`for_in_over_a_secret_ct_array_is_t022_at_the_taint_pass`,
`secret_ct_slice_indexed_is_refused_by_the_kernels_bounds_trap_is_open`
(`crates/sigil-compiler/tests/formal_security.rs`).

## A forge tool's entry took capabilities nobody granted — CLOSED (2026-10-29), RE-OPENED and CLOSED (2026-11-10)

**Re-opened and closed 2026-11-10 (HB-01, audit of `2dbf1d40`).** Measured: the compiler and the
runtime chose the entry by different rules. `tool_entry_capabilities` (`compiler.rs`), whose list
`sigil check` reported under `entry_caps` and `gate_forge_caps` checked `--grant-cap` against,
took the first function whose export name CONTAINED `tool_main`; `find_tool_main`
(`ephemeral.rs`) called `tool__tool_main`, else the first export containing `tool_main`; and the
runtime compared only the NUMBER of capability parameters past the inputs with `IoGrants::caps`,
never a `CapGrant::type_name`. In `module tool;`, `pub fn a_tool_main(.., h: Harmless)` declared
before `pub fn tool_main(.., d: Declassify)` made `sigil check` report `entry_caps: ["Harmless"]`,
and `sigil forge --grant-cap Harmless` ran the real entry, whose one capability parameter was the
`Declassify` it declassified with, while `--grant-cap Declassify` was refused (R822). A module with
`tool_main` in two modules, or only a function whose name contains `tool_main`, compiled and ran.
The precondition was a host that grants a capability type: `sigil-serve` and `sigil-mcp` grant
none.

- NOW. One rule finds the entry on both sides: `sigil_abi::select_tool_entry`, the one export
  named `<module>__tool_main`. The compiler applies it to every function of the compilation, a
  superset of what either ring's module exports, so a module both sides accept names one function
  on both. The runtime refuses a module in which no function export, or more than one, is so named
  (`ToolError::NoEntryPoint`); the compiler refuses (S002) a strict superset of those modules: it
  also counts candidates the module does not export (a private function, a handler or a method so
  named), and refuses a lone candidate that is not a module's `pub fn tool_main` (`a__tool_main`),
  which the runtime would call. Capability grants are compared
  by TYPE NAME at the runtime too: the forge states the entry's types (`entry_caps`, through
  `execute_ephemeral_with_entry_caps`) and grants its `--grant-cap` flags, and the runtime refuses
  (`ToolError::EntryCapsUngranted`) an entry whose capability parameters the stated types do not
  number, or whose types the grants do not name in both directions
  (`IoGrants::entry_caps_mismatch`); `execute_ephemeral`, which is told no type, refuses every
  entry that takes a capability. The reproduction pair now: `check e5` reports `["Declassify"]`,
  `forge e5 --grant-cap Harmless` is R822, `--grant-cap Declassify` runs; the controls are
  unchanged.
- OPEN alongside (Medium, recorded, not fixed here): the taint pass's own `tool_main` identity
  (`TypedFunction::is_tool_main_entry`) still treats a function NAMED `tool_main` in any module as
  the entry for its return-label exception (FG-3a).

Pinned by `tool_entry_is_the_function_named_tool_main_not_a_decoy_beside_it`,
`tool_entry_absent_or_ambiguous_is_s002` (`crates/sigil-compiler/src/compiler.rs`);
`only_a_module_function_named_tool_main_is_an_entry_export`,
`select_tool_entry_takes_the_one_entry_and_refuses_none_or_several` (`crates/sigil-abi/src/lib.rs`);
`entry_caps_are_matched_by_type_name_in_both_directions`, `a_type_taken_twice_needs_one_grant`
(`crates/sigil-runtime/src/grants.rs`);
`the_entry_is_the_export_named_like_tool_main_never_one_containing_it`,
`an_absent_or_ambiguous_entry_is_refused`,
`a_grant_count_matching_the_capability_parameters_is_not_a_grant`,
`a_capability_parameter_is_granted_by_its_type_name` (`crates/sigil-runtime/src/ephemeral.rs`);
`forge_gates_the_capability_types_of_the_entry_not_of_a_decoy`
(`crates/sigil-cli/tests/json_output.rs`).

**Status (2026-10-29):** Closed at the compiler (`compiler.rs`, `tool_entry_capabilities`, S002), at the forge
(`cert_gate.rs`, `gate_forge_caps`, R822) and at the runtime (`ephemeral.rs`,
`ToolError::EntryCapsUngranted`, `ToolError::EntryArity`). Measured 2026-10-29 on `eb1c301f`:

- `compile_tool` chose the entry by NAME alone — any export containing `tool_main` — while the
  project path's canonical predicate (`is_tool_main`) admitted only the two-`i64` signature. So
  `pub fn tool_main(input_ptr: i64, input_len: i64, c: DeclassifyCT, d: Declassify) -> i64` passed
  `sigil check` with a solver-verified certificate, and `sigil forge` ran it: the runtime filled
  every parameter past the first with the input length, so the two capability parameters arrived
  as handles nobody granted, `declassify_ct` then `declassify` consumed them (a release copies its
  value and its handle; it asks the host nothing), and a `@SecretCT` byte of the input left as
  `@Public` output (`05` in, `06` out). The lattice's one intended escape was free to any tool
  that wrote two parameters. The sigil-mainplane CPace tool (`app/cpace_tool.sigil`) was written
  on exactly this and documented it as "the discipline is in the declaration".
- NOW. A `tool_main` is the forge entry ABI or it is S002: two integer inputs (`i64` or `i32`), an
  `i64` return, and after the inputs capability parameters only — refused by `compile_tool` (so by
  every executor) and by `sigil check`, which lists the capability types under `entry_caps`. The
  forge takes `--grant-cap <Type>`, one per capability type the entry takes, and gates the set in
  both directions on every run, cert or no cert: a type the entry takes that no flag grants, or a
  flag for a type the entry does not take, is R822. A granted parameter receives an inert zero
  handle (the forge has no capability table): the grant IS the host's agreement to what the
  capability authorizes. The runtime refuses, on its own, an entry with fewer than two parameters
  and an entry whose parameters past the two inputs outnumber or undernumber `IoGrants::caps`,
  so a module compiled elsewhere meets the same wall; `sigil-serve` and `sigil-mcp` grant none and
  therefore refuse every entry that takes a capability (fail closed; a grant path there is a
  decision not taken here). `run --package` already demanded the two-`i64` Public signature.
- OPEN alongside: the project path (`is_tool_main`) still names only the two-`i64` form as an
  entry; a multi-file project whose tool takes capabilities is "no entry point" there (M003), not
  S002 — a worse message, not an accept.

Pinned by `tool_entry_lists_its_capability_parameters_in_order`,
`tool_entry_without_capability_parameters_lists_none`, `tool_entry_the_forge_cannot_call_is_s002`
(`crates/sigil-compiler/src/compiler.rs`); `gate_forge_caps_matched_types_succeed_whatever_the_counts`,
`gate_forge_caps_ungranted_type_is_missing`, `gate_forge_caps_flag_for_a_type_the_entry_lacks_is_extra`
(`crates/sigil-cli/src/cert_gate.rs`); `entry_capability_parameters_need_grants_and_receive_inert_handles`,
`entry_with_one_parameter_is_refused` (`crates/sigil-runtime/src/ephemeral.rs`); and end to end
through the binary, `forge_refuses_an_entry_capability_nobody_granted`,
`forge_runs_an_entry_whose_capabilities_the_host_granted`, `forge_refuses_a_grant_the_entry_does_not_take`,
`check_json_reports_the_entry_capabilities`, `check_refuses_a_tool_main_the_forge_cannot_call`
(`crates/sigil-cli/tests/json_output.rs`).

---

## `sigil check --package` and `sigil-mcp`'s `sigil_check` pass a tool entry every host refuses — CLOSED, except `check --package`

**Status:** Closed for `sigil-mcp`'s `sigil_check` by remediation car F1 (2026-11-12): it calls
`tool_entry_capabilities` after a successful compile, so it refuses with S002 every entry a host
refuses, the label rule included. Open for `sigil check --package` (an early answer that is wrong;
nothing runs). Recorded 2026-11-10 by the remediation review of HB-02 (car H3, round 2). The ABI
half predates it: neither path had applied the forge entry ABI since that rule landed
(2026-10-29). Owner: the CLI package path (`check_run.rs`, `run_package`), a later car. Review
point: before any claim that `check --package` answers what a host will, and with that path's next
change.

**Vector:** the rules a host applies to a tool's entry (the runtime's selection, the forge entry
ABI, and the result-label rule: the entry's result is declared `@Public`) run in one function,
`checked_tool_entry` (`compiler.rs`), which `compile_tool` and `tool_entry_capabilities` share. So
`sigil forge`, `sigil-mcp`'s `sigil_forge` and `sigil-serve` refuse such an entry (S002), and so
does a single-file `sigil check` or `sigil run`; `sigil run --package` refuses it too (R800, the
same label predicate in `run_package_tool`). One check applies none of the entry rules:
`sigil check --package` certifies a package without looking at its entry, so it passes
`pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 @Secret`, and an entry whose signature
the forge cannot call, which every host then refuses. Until car F1, `sigil-mcp`'s `sigil_check`
passed both as well: it compiled the source as a module and applied no entry rule. Fail closed
at the hosts: no host runs such an entry, so nothing leaks; the cost is an agent told its tool
checks, then refused when it runs.

The refusing paths are pinned by `a_tool_entry_declared_above_public_is_s002`
(`crates/sigil-compiler/src/compiler.rs`, through `compile_tool` and `tool_entry_capabilities`),
`forge_refuses_an_entry_declared_above_public` (`crates/sigil-cli/tests/json_output.rs`, `forge`
and a single-file `check`), `test_sigil_forge_refuses_an_entry_declared_above_public`
(`bench/tests/test_mcp_client.py`, `sigil-mcp`'s `sigil_forge`) and
`package_run_refuses_a_root_entry_declared_above_public` (`crates/sigil-cli/tests/package_cli.rs`,
`run --package`, solver lane). `sigil-mcp`'s `sigil_check` is pinned by
`sigil_check_applies_the_forges_entry_rule` (`crates/sigil-mcp/tests/protocol.rs`): five entries a
host refuses, the `@Secret` result among them, are exactly S002 from `sigil_check` and from
`sigil_forge`.

---

## A constant read as attributed through a pointer-returning call — OPEN

**Status:** Open. Found 2026-11-12 by the second review of the call-summary strata (the
remediation campaign's CA-1); pre-existing, on main before that change. Pinned by
`known_gap_a_constant_through_a_pointer_returning_call_is_read_as_attributed` in
`crates/sigil-compiler/tests/taint_heap_floor.rs`, which is written to fail when the gap is
closed. Owner: `sigil-compiler/taint_check` (the campaign's car T4 closes it). Review point: with
any change to `TaintEnv::regions_of`, its scan twin `scan_prov`, or the call summaries' return
facts. SR-027 in `docs/RESIDUAL_RISKS.md` names it.

**Vector:** the heap-floor rule refuses a secret stored at a bare constant address, but not when the
constant reaches the store through a call whose result the pass reads as a pointer:

```sigil
fn id(p: i64) -> i64 { return p; }
// in a tool beside `let out: i64 = alloc(64);` and `let s: i64 @Secret = 1;`
store8(2048, s & 1);      // T001: the store is unattributed, so UNKNOWN's taint reaches `out`
store8(id(2048), s & 1);  // accepted
```

`TaintEnv::regions_of` mints a fresh region for the result of any call that may return a pointer,
so the result always names a region, even when it is the constant argument passed back. A value
that is a pointer on one path and a constant on another behaves the same: a constant adds no
region to a union, so a store through `pick(p, k)` with `pick` returning `p` or `4096`, or through
a local rebound to a constant on one path, is attributed to `p`'s region alone. Whether the stored
byte can then be read back as public depends on the memory layout, which this entry does not
probe: the rule and its refused twin are the evidence.

---

## A call by a name two functions share is walked against the first one defined — CLOSED (car C7's backstop, car C8)

**Status:** Closed, both halves, by refusal before the taint pass: a generic's instance and a free
function spelled like it since remediation car C7's backstop, and a method and a free function
spelled like its mangled name since car C8's third commit (both below). Found 2026-11-13 by the
final review of the remediation campaign's lane T (its B3; the hub's row NC-3, uncounted);
pre-existing, on main and at every round of car T3. Pinned by
`known_gap_a_call_by_a_shared_name_takes_the_first_definitions_labels` in
`crates/sigil-compiler/tests/taint_join_soundness.rs`, its name kept, now a regression test: sh5 and
sh9 are N002 with the free function defined first and with the method first, and sh8 is T285 in both
its orders; every order was measured (below). Owner: `sigil-compiler/taint_check`. Review point:
with any change to `find_function`, to how a call names its callee, or to how methods and generic
instances are named. What is left: `find_function` still finds a callee by name, and it is right
because every program the checks accept gives that name one function (car C8's survey, in the entry
"One spelling, two functions or two layouts"). Two changes would make it hold by construction,
recorded and not built: a spelling that cannot coincide (R1), with `__` reserved in the names a
source defines, or a resolution of each call to its callee by identity rather than by name.

**Vector (before car C8):** two functions a source defines can share a name: a method and a free
function spelled like its mangled name (`Box::put` and `Box__put`). Since car T3's third round
(NC-2) the call summaries leave such a name out, so every call and edge naming it takes the
program-wide bound, in every order. The walk of a call, though, takes the callee's parameter labels
and `@Flow` from `find_function`, which returns the first function of that name in program order, so
the taint pass's verdict follows the order the two are defined in:

```sigil
record Box { v: i64 }
impl Box {
    fn put(self: Box, p: i64 @Secret) -> i64 @Secret { return 0; }
}
fn Box__put(b: Box, p: i64) -> i64 { return p; }
fn top(s: i64 @Secret) -> i64 @Secret {
    let b = Box { v: 1 };
    let r: i64 @Secret = Box__put(b, s);  // a secret into the free function's public `p`
    return r;
}
```

Measured on 2026-11-15 on car T3's round 4, every order of each program, each run twice:

- the program above (the review's sh5): T001 in the 12 orders that define `Box__put` before
  `impl Box`. In the other 12 the pass reads the method's `@Secret` parameter and accepts, and
  only the formal check refuses (I013, its CSIR verification failing closed).
- sh9 (`Box__put`'s `p` and result `@Flow`, the method's plain, `top` public throughout): accepted
  in the 12 orders that define the free function first, I013 in the other 12.

Wherever the walk read the wrong function in these taint-labelled witnesses, the formal check
refused, so none of them compiled; it is the taint pass's own verdict that follows the order. An
unlabelled pair does compile, and one body runs for both: `Cx::get` beside a plain `Cx__get` of one
signature returns 14 or 2080 where 1047 is meant, by the order the two are defined in (C7's last
review, its S1; the third route of the entry "One spelling, two functions or two layouts", above,
closed by car C8's third commit). The definition-order pins
(`the_taint_verdict_does_not_depend_on_definition_order`, the closure groups) cover programs whose
functions have distinct names. The review found that none of the 458 tracked files that reach type
checking defines a shared name (its N4).

**The generic half, closed by refusal (remediation car C7's backstop, 2026-11-17).** A generic's
instance and a free function spelled like it (`gk<i64>` and `gk__i64`) shared a name the same way:
sh8 (`gk<T>(x: T, y: i64)` beside `gk__i64(x: i64, y: i64 @Secret)`, `top` passing a secret to
`gk(1, s)`) was accepted by the pass in all 6 orders and refused only by the formal check's internal
I013 (measured 2026-11-15 on car T3's round 4). Since car C7's backstop an instance key that is the
name of a function the source defines is refused where the key is reserved (T285,
`MonomorphTracker::reserve_specialization` in `type_check/types.rs`), whichever is defined first, so
such a pair never reaches the taint pass. Measured 2026-11-17 on the car's CLI debug build: sh8 is
T285 in all 6 orders, and so are the generic programs of NC-2's test
(`functions_sharing_a_name_share_no_summary`): the pair whose closure stores a secret, in all 6
orders, and `dup_generic`, each T001 before. A method of an impl with no type parameters is no
instance, and no key is reserved for it, so the backstop left the method half as above.

**The method half, closed by refusal (remediation car C8's third commit, 2026-11-22).** Name
resolution files each impl method by its mangled name (`Type__method`) with the module's item names,
so a method and a free function spelled like its mangled name are refused at their two declarations
(N002, `resolve_module_items` in `name_resolution.rs`), whichever is defined first, and the pair
never reaches the taint pass. Measured 2026-11-22 on the car's CLI debug build against car C7's
head: sh5 is N002 in all 24 orders (T001 in 12 and I013 in 12 before), sh9 N002 in all 24 (accepted
in 12, the free function defined first, where one body ran for both of its calls, so the refusal is
a fix; I013 in 12 before; C8's first review, its N2), and so are the method programs of NC-2's test
(`functions_sharing_a_name_share_no_summary`): `mdup_a`, `mdup_b` and `dup_method`, each T001
before; their control, named apart, stays T001. The unlabelled pair, `Cx::get` beside `Cx__get`, is
N002 in either order (`a_method_beside_a_plain_function_of_its_spelling_is_refused` in
`crates/sigil-runtime/tests/construct_slot_width.rs`). The effect check's twin of this entry, the
audit's "A free function named like a mangled method defeats the effect check" (below), is closed by
the same commit.

---

# Entries registered by the audit of 2026-11-22

Every entry from here to the end of the file was found by an independent audit of `ebee71b3`
(conformance testing of each checker against the rule it states) and is registered here
unfixed. Each was reproduced on the solver build beside a refused twin or a correct control.
Every program whose gap is a wrong VERDICT was also accepted by the default build of `2dbf1d40`
(2026-11-04), so none of those was introduced by the remediation campaign of 2026-11-10; the
gaps that are wrong values, host behaviour or certificate behaviour were measured on `ebee71b3`
only. The pins live in three files named
`known_gaps_2026_11_22.rs`: `crates/sigil-compiler/tests/` (verdicts), `crates/sigil-runtime/tests/`
(executed values) and `crates/sigil-cli/tests/` (certificates). One more is in
`crates/sigil-runtime/tests/selfhost_backend_parity.rs`, for the reason its entry gives. Each
test is written to fail when its gap is closed. The audit's own identifier is given in each
status line. One half of one entry was closed by remediation car C7 (#887) before this section
landed, and its test is a regression test: "Typestate states and capability deadlines are
missing from the instance key" says which half. Remediation car C8 closed one more entry after the
section landed, "A free function named like a mangled method defeats the effect check", whose two
tests are regression tests since.

## A `for`-in loop variable is labelled once and never re-floored — OPEN

**Status:** Open (audit IF-1). Pinned by
`known_gap_for_in_variable_is_not_refloored_after_a_secret_store` (compiler). Owner:
`sigil-compiler/taint_check`. Review point: with any change to how `ForIn` binds its variable or
to the heap floors a store raises.

**Vector:** the loop variable of `for x in arr` takes the array's label once, at loop entry. A
store of a `@Secret` into the array's storage inside the body is seen by a later `arr[i]` (T001)
but not by `x`:

```sigil
let arr: [i64; 2] = [0, 0];
for x in arr { store8(b + 20, s); total = total + x; }   // accepted
for i in 0..2 { store8(b + 20, s); total = total + arr[i]; }   // T001
```

The accepted tool returns its `@Secret` input byte.

**What closes it:** the loop variable re-read at the floor of the array's storage on every
iteration, as an indexed read is.

---

## Memory reclaimed from a region is handed out again as clean — OPEN

**Status:** Open (audit IF-2). Pinned by
`known_gap_region_reclaim_hands_back_secret_bytes_as_clean` (compiler). Owner:
`sigil-compiler/taint_check`. Review point: with any change to region reclamation or to the
region an `alloc` result is given.

**Vector:** a `@Secret` aggregate lives and dies inside `region r(64) { .. }`. The region's end
rewinds the allocator without clearing, the next `alloc` gets a fresh, clean region over the same
bytes, and the tool returns that buffer. The same byte stored into the returned buffer directly
is T001.

**What closes it:** either the bytes are cleared on reclaim, or an allocation that can reuse a
reclaimed span inherits the floor of what was stored there.

---

## A pattern or loop variable that reuses a pointer's name gets the wrong region — OPEN

**Status:** Open (audit IF-3 and IF-4, two code sites). Pinned by
`known_gap_match_binding_reusing_a_pointer_name_drops_its_region` and
`known_gap_range_for_variable_reusing_a_pointer_name_keeps_the_stale_region` (compiler). Owner:
`sigil-compiler/taint_check`. Review point: with any change to how a scope restores bindings.

**Vector:** regions are keyed by name and are not saved and restored with the binding.

- `match 7 { out => { } }` rebinds `out` for the arm. After the arm the outer `out` is restored
  without its region, so `store8(out, s); return out..` is accepted. Binding any other name is
  T001. `if let` and `while let` lower to the same `match`.
- `for p in buf..buf + 1 { store8(p, s); }` after `let p = alloc(1)`: the loop variable keeps the
  earlier `p`'s region, so the store is attributed to the wrong buffer and returning `buf` is
  accepted. With a fresh variable name it is T001.

**What closes it:** a binding's region saved and restored with it at every scope that can shadow
(match arms, loop variables, block shadows).

---

## A pointer rebuilt under control dependence carries no region — OPEN

**Status:** Open (audit IF-5). Pinned by
`known_gap_pointer_rebuilt_under_control_dependence_has_no_region` (compiler). Owner:
`sigil-compiler/taint_check` (`regions_of`). Review point: with any change to how regions flow.

**Vector:** regions follow data flow only. `q` built as
`if (out & bit) != 0 { q = q + bit; }` over 31 bits equals `out` and names no region, so a tool
that stores a secret through `out` and returns `q` is accepted. `q = q + out` is T001. No
constant address is involved, so this is distinct from the constant-sink entry.

**What closes it:** a value assigned under a condition that reads a regioned pointer takes that
pointer's regions, as it takes its label.

---

## A `let` label is not a floor for what the binding holds — OPEN

**Status:** Open (audit IF-6, IF-7 and IF-8, three code sites). Pinned by
`known_gap_assignment_resets_a_declared_secret_label`,
`known_gap_record_let_drops_its_declared_label` and
`known_gap_declared_secret_aggregate_does_not_floor_raw_loads` (compiler), and executed by
`known_gap_an_accepted_tool_returns_the_byte_it_declared_secret` (runtime). Owner:
`sigil-compiler/taint_check`. Review point: with any change to `let` or assignment labelling.

**Vector:** a declared label is applied where the declaration is written and nowhere else.

```sigil
let mut key: i64 @Secret = 0;
key = load8(input_ptr);          // `key` is now Public; store8(out, key) is accepted
let k: Key @Secret = Key { hi: load8(p), lo: load8(p + 1) };   // fields bind at the
                                                               // initialisers' labels
let k: [i64; 1] @Secret = [load8(p)];   // the raw-load floor rises by the initialiser's label
```

In each case the twin that carries the label on the value itself is T001. The first program
returns its input byte when run.

**What closes it:** a declared label joined into every later write to the binding, into each
field a record `let` binds, and into the floor a heap-resident `let` raises.

---

## `contains` with a `@SecretCT` needle is accepted — OPEN

**Status:** Open (audit IF-9). Pinned by
`known_gap_contains_with_a_secret_ct_needle_is_accepted` (compiler). Owner:
`sigil-compiler/taint_check` (constant-time rules) and the kernel's array-operand check. Review
point: with any change to `ArrayOrSliceContains` or to the T020 family.

**Vector:** `a.contains(k)` lowers to a scan that leaves at the first match. With `k @SecretCT`
it is accepted; the same scan written as a loop with `break` is T020. No timing was measured.

**What closes it:** the needle held to the constant-time rules, or a scan that does not exit
early for a `@SecretCT` operand.

---

## A tuple turns a narrowed capability back into a full one — OPEN

**Status:** Open (audit CP-1). Pinned by `known_gap_a_tuple_restores_a_narrowed_capability`
(compiler; the refused twin is C003 with the solver and the kernel's I013 without). Owner:
`sigil-compiler` (`infer_tuple_expr`, `air_capability_v2`). Review point: before any claim that
aggregate smuggling (Attack 06b) is closed.

**Vector:** Attack 06b was closed by forbidding capabilities in records, enums and arrays. Tuples
came later, lower through the record machinery, and have no such gate:

```sigil
return needs_full(f.restrict(burn));                       // C003
let t = (f.restrict(burn), 1); let (r, n) = t;
return needs_full(r);                                      // accepted, solver_verified: true
```

A field read is given full authority by the Z3 collector, and the linked kernel accepts the
program too. The same shape reaches `spawn`. The runtime has no facet semantics to backstop it.

**What closes it:** tuples refused as carriers of a capability, as the other aggregates are, or
authority tracked through a tuple element.

---

## A state capability moved in one handler is still usable in the next — OPEN

**Status:** Open (audit CP-2). Pinned by
`known_gap_a_state_capability_moved_in_start_still_mints_in_a_later_handler` (compiler). Owner:
`sigil-compiler/ownership`. Review point: with any change to the construction-phase rule for
`Start`, or to `cap_mint`.

**Vector:** ownership is checked one function at a time. `Start` moves `admin` into a child with
`spawn::<Holder>(admin)`; using `admin` again in `Start` is O001, but `Tick` may still
`grant(&admin, ..)` and `mint` under it. Run with two inputs, the program minted twice after the
authority had been given away. The runtime's `cap_mint` checks no authority.

**What closes it:** a state field that any handler can move treated as possibly empty in every
other handler, or moves of state capabilities refused outright.

---

## A second state field of one capability type is never initialised — OPEN

**Status:** Open (audit CP-3). Pinned by
`known_gap_a_second_capability_state_field_is_never_initialised` (compiler). Owner:
`sigil-compiler/type_check` (`validate_actor_capability_state`). Review point: with any change to
how spawn arguments populate state.

**Vector:** a capability field must be provided by an `init` parameter of its type, and the check
asks only whether SOME parameter has that type. `state { a: Fuel, b: Fuel } init(f: Fuel) {}` is
accepted; `b` has no source and can be drawn from and passed to a child, and the program ran to
completion. The audit's reviewer observed `b` reading as capability 0, with the runtime refusing
where the actor does not own that capability.

**What closes it:** one `init` parameter per capability field, matched positionally as the
runtime populates them.

---

## `draw` yields any number of capabilities from a `Declassify` — OPEN

**Status:** Open (audit CP-4). Pinned by `known_gap_draw_multiplies_a_declassify_capability`
(compiler). Owner: `sigil-compiler/ownership` and the capability model. Review point: before any
claim that a `Declassify` grant bounds the number of releases in an actor.

**Vector:** a handler may not spend its state capability (`declassify(s, d)` is C010), but
`d.draw(1)` is a fresh capability it may spend, and `draw` does not consume `d`. Two releases per
dispatch are accepted and ran for three dispatches. In a forge tool the same program traps,
because `draw` is not available there. `lang-ref.md` describes `Declassify` as linear.

**What closes it:** a decision on what `draw` means for a capability with no quantity; either it
is refused there, or the release count is bounded by a declared quantity.

---

## A narrowed `Admin` still satisfies the mint gate — OPEN

**Status:** Open (audit CP-5). Pinned by `known_gap_a_narrowed_admin_still_mints` (compiler).
Owner: `sigil-compiler/type_check/capability_tc`. Review point: with any change to the mint gate.
The comment at the gate calls the mask check a follow-on; this entry is its ledger row.

**Vector:** `mint Token for r` needs an `&Admin` borrow in scope (T273 without one) and does not
read the borrow's authority. `a.restrict(other)`, with `mint_tok` removed, still mints, and the
compile is certified `solver_verified: true`.

**What closes it:** the mint authority read from the borrowed capability's mask.

---

## Sibling draws and a second `slot_take` are caught only at run time — OPEN

**Status:** Open (audit CP-6). Pinned by `known_gap_sibling_draws_are_not_summed` and
`known_gap_a_second_slot_take_is_accepted` (compiler). Owner: `sigil-compiler` (the quantity
constraints and `ownership`). Review point: with any change to draw or slot accounting.

**Vector:** each draw is checked against its source alone, so `a.draw(6)` twice from an `a` of 10
is accepted (one draw of 20 is C002) and fails when run with `InsufficientFuel`. A slot is not
linear on a take, so `slot_take(s)` twice is accepted (the same capability consumed twice with no
slot is O001) and the second take traps when run. Both fail closed, at run time.

**What closes it:** draws from one source summed along each path, and a take that leaves the
slot empty for the checker.

---

## A pattern's enum name is not checked against the scrutinee's type — OPEN

**Status:** Open (audit TY-1). Pinned by
`known_gap_a_pattern_enum_is_not_checked_against_the_scrutinee` (compiler) and executed by
`known_gap_a_deny_value_takes_the_other_enums_allow_arm` (runtime). Owner:
`sigil-compiler/type_check/statements`. Review point: before any claim that `match` is checked.

**Vector:** a qualified pattern's enum name is taken as written, an unknown enum has no
diagnostic, and coverage is counted by bare variant name.

```sigil
enum A { Deny, Allow }
enum B { Allow, Deny }
match a { B::Allow => { return 1; }, B::Deny => { return 0; } }   // a: A, accepted
```

`A::Deny` and `B::Allow` share tag 0, so the Allow arm runs for Deny. A pattern naming an enum
that does not exist is accepted too. A `B` value where an `A` is expected is T071. The audit's
reviewer also showed an integer read as a record pointer and a `where` precondition bypassed by
the same route; those are not pinned here.

**What closes it:** a pattern's enum resolved and required to be the scrutinee's, with an
unknown enum refused.

---

## Compound assignment on a field or element does not check its operator — OPEN

**Status:** Open (audit TY-2). Pinned by
`known_gap_compound_assignment_on_a_place_ignores_its_operator` (compiler). Owner:
`sigil-compiler/type_check/statements`. Review point: with any change to assignment checking.

**Vector:** a compound assignment to a local is desugared and checked as `x = x op rhs`. On a
field or element only the two sides' compatibility is checked, so `arr[0] += y` on records is
accepted (`o.p = o.p + y` is T054) and adds two record pointers. `arr[0] += y; arr[0] -= x;`
left the element pointing at an unrelated record, whose fields were then read.

**What closes it:** the operator checked against the place's type, as the desugared form is.

---

## A method call's receiver is not checked against the method's `self` type — OPEN

**Status:** Open (audit TY-3). Pinned by
`known_gap_a_method_receiver_is_not_checked_against_self` (compiler). Owner:
`sigil-compiler/type_check/expressions/methods`. Review point: before any claim that typestate
holds across method calls.

**Vector:** methods are found by the receiver's bare type name. `c.readx()` with
`c: File<Closed>` runs a method defined only in `impl File<Open>`; the same body as a free
function taking `File<Open>` is T266. The audit's reviewer also showed two impls of one method
name resolving to the wrong body, and `impl R { fn rd(self: Q) }` reading an `R` as a `Q`.

**What closes it:** the receiver's full type, typestate included, unified with the method's
`self` type.

---

## Typestate states and capability deadlines are missing from the instance key — OPEN (its capability-deadline half CLOSED by car C7's backstop)

**Status:** Open for typestate states; closed by refusal for capability deadlines (audit TY-4).
Car C7's survey of instance keys (#887) registered both halves as inferred and not probed, in an
entry of its own ("Two instance keys left blind: a state marker and a capability's deadlines"),
which is folded into this one now that the two changes have met (2026-11-26): the audit's two
programs are the probes. The state half is pinned by
`known_gap_typestate_is_missing_from_the_instance_key`, written to fail when it closes; the
deadline half by `a_capability_deadline_under_a_reserved_instance_key_is_refused`, its regression
test (both in `crates/sigil-compiler/tests/known_gaps_2026_11_22.rs`). Owner: `sigil-compiler` (the
instance key, `mangle_type` in `air.rs`; its reservation,
`MonomorphTracker::reserve_specialization` in `type_check/types.rs`; the typestate pass). Review
point: before any claim that two instances that differ only in a state are each checked at their
own types.

**Vector:** `mangle_type` drops every state marker from a key, by design (NC-1, ST-1): one
instance serves every state, its AIR byte-identical, and `state_polymorphic_impl_method_compiles`
(`crates/sigil-compiler/tests/typestate_ts3.rs`) runs one such method at two states. But an
instance's body is checked at its first key's types only. So `via<T>` checked at `Door<Unlocked>`
is reused for `Door<Locked>`, and `enter` runs on a locked door; alone, the locked instance is
T266. A capability type mangles as `cap_{name}`, without its parametric deadlines, so in the same
way an `Approval(2025)` was accepted where `Approval(2030)` is required once an `Approval(2030)`
instance existed (T195 alone), certified `solver_verified: true`.

**The deadline half, closed by refusal (car C7's backstop, #887).** Where an instance key is
reserved, a key already bound to other type arguments is refused (T285), and that comparison sees
a capability's deadlines. The second instance, asked for at `Approval(2025)` under the key
`Approval(2030)` reserved, is T285. Measured 2026-11-26 on the tree that holds both changes: the
audit's program, unchanged, is exactly T285 where `ebee71b3` accepted it, and its twin is T195 as
before. The two instances are refused, not told apart: one generic used at two deadline lists of
one capability does not compile.

**The state half stands.** The same comparison drops state markers, as the key does, so two
instances that differ only in a state are not refused: the typestate program is accepted on that
tree as on `ebee71b3`.

**What closes it:** every component of a type argument that the checker distinguishes spelled
into the instance key, or each such body checked for every state it serves.
---

## Function-type parameters are compared in the wrong direction — OPEN

**Status:** Open (audit TY-5). Pinned by
`known_gap_function_type_parameters_are_compared_in_the_wrong_direction` (compiler). Owner:
`sigil-compiler/type_check/resolve`. Review point: with any change to `Fn` type compatibility.

**Vector:** a closure taking a pure `Fn() -> i64` is accepted for a parameter of type
`Fn(Fn() -> i64 ! { Log }) -> i64`. The callee then hands it a `Log` function, and a `tool_main`
that declares no effects runs it. Passing the `Log` closure for a pure parameter directly is
T071. The same comparison would let a capability closure needing a later deadline be called with
an earlier one (reported, not pinned).

**What closes it:** function-type parameters compared contravariantly, effect row included.

---

## `alloc` is charged to a row only when the program names `Alloc` — OPEN

**Status:** Open (audit EFF-1). Pinned by `known_gap_alloc_is_uncharged_when_no_row_names_it`
(compiler) and `known_gap_an_allocating_tool_is_certified_with_no_effects` (CLI). Owner:
`sigil-compiler/effect_check` and `type_check/effect_infer`. Review point: before any claim that
`effects_required` lists every effect a module performs.

**Vector:** both passes charge the `alloc` intrinsic through a registry lookup of the name
`Alloc`, which succeeds only if some row or declaration in the program spells it. With no such
row an outer-ring `! {}` function may call `alloc` (E001 once `effect Alloc;` is declared). A
tool whose `tool_main` calls `alloc` and names `Alloc` nowhere is certified with
`effects_required: []` and passes `verify-cert --forbid-effect Alloc`, re-derivation included;
with `! { Alloc }` written, the certificate lists `Alloc` and the same policy refuses it. The
audit measured the same on the documented byte-copy tool with its row removed.

**What closes it:** `Alloc` registered unconditionally, so the intrinsic is always charged.

---

## A free function named like a mangled method defeats the effect check — CLOSED (car C8)

**Status:** Closed (audit EFF-2) by remediation car C8's third commit, 2026-11-26: name resolution
files each impl method by its mangled name with the module's item names, so the free function
`R__go` beside the method `R::go` is refused at its two declarations (N002, `resolve_module_items`
in `name_resolution.rs`), with the free function's row declared or not, before the effect check
runs; the twin with no shared name is E001 as before. Pinned, as regressions, by
`a_function_named_like_a_mangled_method_is_refused_at_its_declaration` (compiler) and
`shp_a_function_named_like_a_mangled_method_is_refused_by_production` in
`crates/sigil-runtime/tests/selfhost_backend_parity.rs`, whose control still compiles alike in both
compilers. Owner: `sigil-compiler/effect_check` (`find_function`). Review point: with the entry "A
call by a name two functions share is walked against the first one defined", closed by the same
commit: `find_function` still takes the first function of a name, which is right while every
program the checks accept gives a name one function.

**Vector (before car C8):** the effect check takes the first function of a name. A free function `R__go` with no
effects answers for the method `R::go ! { NetIO }`, which is the body the emitted call reaches,
so a `! {}` caller is accepted and runs it. In the taint pass the same lookup is backstopped by
the kernel; here nothing refuses. The program-level `effects_required` still lists `NetIO`.

**The two compilers disagree on this program.** Found while registering the entry: the
committed self-hosted compiler (`seed/sigil-seed.wasm`), handed the same accepted program, emits
a module whose `tool_main` calls the free function, where production's calls the method. Both
modules validate, one call index differs, and run they answer 1 and 7. The disagreement follows
the shared name, not the missing row: with `tool_main` declaring `! { NetIO }` the two still
diverge, and with the free function renamed `R_go` the self-hosted module is production's, byte
for byte. Claim 54 (`docs/CLAIMS.md`) holds as worded, since none of its gated corpora holds a
program of this shape, but it does not extend to this one. The programs are pinned in the
gate's own file, which its test-source corpus does not read, rather than appended to
`SHP_KNOWN_DIVERGENT`: that set is shrink-only and names self-host regressions to mirror or
fence, and this is a program production should refuse. Written as a string literal in any other
file under `crates/*/tests`, the entry's program fails `shp_divergence_is_exactly_the_pinned_set`
as a new divergence (label suffix `#73b7a700`), which is the reproduction.

**Closed by:** car C8's third commit, the route this entry named: production refuses the shared
name, so the program has left the gate's scope and the divergence with it. A fix that only made the
effect check resolve by identity would have left the declared-row program accepted and divergent.

---

## Privacy is enforced for free functions only — OPEN

**Status:** Open (audit EFF-3). Pinned by
`known_gap_privacy_is_enforced_for_free_functions_only` (compiler). Owner:
`sigil-compiler/type_check`. Review point: before any claim that a module's private items are
unreachable from another module.

**Vector:** `lang-ref.md` says items inside a module are private by default. A private free
function is T155 (qualified) or T062 (bare) from another module. A private record can be
constructed, its private method called, and a private associated function called, in one case
without a `use`. The `visibility` field of these items is parsed and not read.

**What closes it:** the same visibility rule applied to records, enums, aliases, constants,
methods and associated functions.

---

## The `str_from_raw` gate is a module-name check — OPEN

**Status:** Open (audit EFF-4). Pinned by
`known_gap_a_user_module_named_string_may_forge_a_str` (compiler). Owner:
`sigil-compiler/type_check/expressions/intrinsics`. Review point: before any claim that a `str`
header cannot be forged (`docs/specs/strings.md` section 4 says the primitive is contained twice).

**Vector:** T257 refuses `str_from_raw` outside the module NAMED `string`, and a program may
declare its own `module string;`, which suppresses the standard one. That module forged a
7,000,000-byte `str` at address 0. Separately, `vec_load` with a `Vec<str>` witness returns a
forged `str` from any module.

**What closes it:** the gate keyed on the standard library's own module identity, and `vec_load`
refused for `str` elements outside it.

---

## A user module named like a standard one replaces it inside the standard library — OPEN

**Status:** Open (audit EFF-5). Pinned by
`known_gap_a_user_module_named_strings_replaces_the_standard_one` (runtime). Owner:
`sigil-compiler/ambient_stdlib`. Review point: with any change to ambient module suppression.

**Vector:** declaring a module with a standard module's name suppresses the standard one while
the standard code that depends on it is still injected. A user `strings::str_bytes_eq` that
always answers true made `BoundedSet_str_16::contains("pear")` true for a set holding only
`"apple"`. Ring and effect checks still held in the audit's probes.

**What closes it:** a user module that collides with an ambient one refused, or standard code
bound to the standard module regardless of user declarations.

---

## `alloc` truncates its size to 32 bits — OPEN

**Status:** Open (audit CG-1). Pinned by
`known_gap_vec_with_capacity_past_four_gib_overwrites_another_vector` (runtime). Owner:
`sigil-compiler/wasm`. Review point: with any change to how an allocation size reaches the host.

**Vector:** the size is passed with a plain 64-to-32-bit wrap, so `alloc(2^32 + 16)` returns 16
bytes. `Vec::with_capacity(2^29 + 1)` therefore gets an 8-byte buffer with its full capacity
recorded: the second `push` lands on the vector's own header and the third wrote element 0 of an
unrelated vector (4242 where 1111 was stored). `docs/specs/strings.md` assumes `alloc` traps
long before truncation. One attempt to carry a label through this was refused (T001: `Vec`
methods take Public values).

**What closes it:** a size that does not fit in 32 bits trapped before the call.

---

## A `Vec` grown inside a region is freed with the region — OPEN

**Status:** Open (audit CG-2). Pinned by
`known_gap_a_vec_grown_inside_a_region_is_freed_with_it` (runtime). Owner: `sigil-compiler`
(region escape check and reclamation). Review point: before any claim that no region value
escapes.

**Vector:** a `Vec` created before `region r(..) { .. }` and pushed past its capacity inside it
reallocates in the region's span. The escape check does not consider that `push` allocates
storage owned by the longer-lived receiver, the region's end rewinds the allocator, and later
allocations overwrite the vector's elements.

**What closes it:** a growing method call on a receiver born outside the region refused inside
it, or its allocation made in the receiver's region.

---

## A 64-bit index is truncated before its bounds check — OPEN

**Status:** Open (audit CG-3). Pinned by
`known_gap_a_64_bit_index_is_truncated_before_its_bounds_check` (runtime). Owner:
`sigil-compiler/air` (`index_for_bounds_check`, `emit_vec_bound_trap`). Review point: with the
entry "A negative `i32` index read and wrote past its buffer", which fixed the 4-byte case.

**Vector:** an 8-byte index is wrapped to 32 bits and then compared, so `a[2^32]` reads element
0 and `a[2^32 + 2]` element 2 where a trap is due. The element read is always inside the same
object. Array and `Vec` reads and writes, `byte_at` and slice elements are affected; `substr` is
not.

**What closes it:** the comparison made at the index's own width.

---

## `first()` and `last()` on a slice of 8-byte elements store past their cell — OPEN

**Status:** Open (audit CG-4). Pinned by `known_gap_slice_first_stores_past_its_option_cell`
(runtime). Owner: `sigil-compiler/air` (the slice `Option` intrinsic). Review point: with
SR-032's rule that a construct's parts are laid out by their slot.

**Vector:** the result cell is sized from the generic `Option` entry (a 4-byte payload) and the
element is stored at its own width. For `&[i64]` the high half of the payload lies in the next
allocation, whose first word then overwrites it: `0x0123456789abcdef` read back as
`0x0000000289abcdef`.

**What closes it:** the cell sized from `Option` at the element type.

---

## `?` leaves a region without its limit check, and a negative limit is no limit — OPEN

**Status:** Open (audit CG-5). Pinned by `known_gap_try_leaves_a_region_without_its_limit_check`
and `known_gap_a_negative_region_limit_is_no_limit` (runtime). Owner: `sigil-compiler` (T068 and
the region limit check). Review point: with any change to region exits.

**Vector:** an explicit `return` inside a region body is refused as unsupported control flow
(T068), but the check looks at statement kinds only, and `?` is an expression: leaving through
it skips the limit check and the reclamation. Separately the limit is truncated to 32 bits and
compared unsigned, so a limit computed to -1 allows about 4 GiB.

**What closes it:** `?` refused in a region body like `return`, and a negative limit refused or
trapped.

---

## `fs_read` and `fs_list` tell existing paths from missing ones without a grant — OPEN

**Status:** Open (audit HOST-1). Pinned by
`known_gap_fs_read_tells_existing_from_missing_paths_without_a_grant` (runtime). Owner:
`sigil-runtime/ephemeral`. Review point: with any change to the file shims.

**Vector:** both shims canonicalise the path before they consult the grant. A missing path
answers 404 and an existing, ungranted one 403, with no `--fs` at all, so a tool can test any
host path for existence. README: with no grants "every FFI call returns 403". On Windows,
resolving a UNC path also contacts the named host (inferred, not run).

**What closes it:** the grant consulted first, on the path as given, and one answer for every
refusal.

---

## `verify-cert` reads effect policy from the certificate when `compiler_version` differs — OPEN

**Status:** Open (audit CERT-1). Pinned by
`known_gap_verify_cert_trusts_an_edited_certificates_effect_list` (CLI). Owner:
`sigil-cli/cert_gate`. Review point: before any claim that `--forbid-effect` or `--allow-effect`
is a policy gate.

**Vector:** `compiler_version` is not covered by any fingerprint. When it differs from the
running compiler's, `verify-cert` prints "rederivation skipped" and succeeds, and the effect
gates read the certificate's own `effects_required`. A certificate with `NetIO` deleted and the
version string changed passes `--forbid-effect NetIO` for a tool whose row is
`! { NetIO, Alloc }`. The certificate as issued is refused. The gate already treats this skip as
hostile for `solver_verified`.

**What closes it:** a version mismatch refused wherever a policy option is given, or the effect
list always re-derived from the source.

---

## A multi-file certificate's source fingerprint covers no source text — OPEN

**Status:** Open (audit CERT-2). Pinned by
`known_gap_a_multi_file_source_fingerprint_ignores_the_sources` (CLI). Owner: `sigil-cli`
(`args`, `check_run`). Review point: before any claim that a certificate binds a project's
sources.

**Vector:** with more than one source file the fingerprinted text is empty, so the fingerprint
covers 12 bytes of name framing and does not change when a source is edited. On the solver build
`run a.sigil b.sigil --cert` accepted edited sources against the original certificate. An edit
that changes the emitted module or the formal report is still caught (R819).

**What closes it:** the canonical multi-file framing the README describes applied to the
fingerprint.

---

## A solver-off `sigil-serve` runs tools it did not solver-verify when no certificate is configured — OPEN

**Status:** Open (audit SRV-1). Not pinned by a test: the reproduction needs the `sigil-serve`
binary and a service file, and this change adds no harness for either. Reproduced by the audit's
reviewer on the default build: `sigil-serve service.json --once <tool>` executed a tool that
`sigil forge` refuses with R817; the code path was then read to confirm it. Owner:
`sigil-serve/host`. Review point: with any change to `from_config_with_context`.

**Vector:** the solver check sits inside `gate_tool_certificate`, which runs only for a tool
with a `cert` configured. The CLI made the same check unconditional because omitting `--cert`
bypassed it.

**What closes it:** the solver check applied to every served tool, as `forge` applies it.

---

## `sigil-mcp` takes every grant from the request — CLOSED, except what a ceiling does not bound

**Status:** Closed 2026-11-29 (audit MCP-1) for the grants themselves. Open for what a grant
ceiling does not bound, listed under "Still open" below. Owner: `sigil-mcp`, and `sigil-runtime`
for the address rule. Review point: before `sigil-mcp` is offered to a caller the operator does
not trust with every host its ceiling names, and before any ceiling that allows `*`.

**Vector, as recorded:** read roots, write roots, key-value stores, network hosts and secret
values all came from the request's `grants`, and the server checked only their shape. There was
no operator allowlist or ceiling. `fs_write`, `kv` and `kv_write` were accepted although the
published tool schema listed only `fs` and `net` with `additionalProperties: false`; in the audit
reviewer's run a submitted tool overwrote an existing file. `docs/MCP-SERVER.md` called the
grants "user-approved", which describes the calling harness, not anything the server enforces.

**What closed it:** the operator's policy (`crates/sigil-mcp/src/ceiling.rs`), chosen once at
start-up. With nothing set the server grants nothing and refuses a request that carries any grant
(R825). Under `SIGIL_MCP_GRANT_CEILING=<file>` a request is granted as asked when every entry is
within the operator's ceiling and refused whole (R825) when one is not; the operator holds each
key-value namespace's directory and each secret's value, so neither comes from the caller. The
recorded behaviour remains as a stated opt-out, `SIGIL_MCP_ALLOW_CALLER_GRANTS=1`. The published
schema lists all eight categories.

- `a_server_without_a_ceiling_runs_a_tool_and_grants_nothing`,
  `a_ceiling_grants_what_is_within_it_and_refuses_the_rest`,
  `a_grant_policy_the_server_cannot_honour_stops_it_starting` and
  `a_ceiling_file_rewritten_after_the_server_started_widens_nothing`
  (`crates/sigil-mcp/tests/protocol.rs`), through the real binary: each category refused on a
  closed server, each granted within a ceiling and refused outside it at exact messages, a clock
  tool that is answered under a granted clock and not without one, no answer or log repeating a
  secret's value, exit 2 on a policy that cannot be honoured (a ceiling its own write roots
  reach included), and a second server as the control for the rewritten file.
- The host-pattern rule is held to the runtime's own gate (`IoGrants::net_allowed`), not a copy
  of its rule: `a_pattern_within_the_ceiling_reaches_no_host_the_ceiling_refuses`, with
  `anti_stub_a_planted_wrong_rule_is_caught` (three wrong rules, each shown to open an escape),
  `the_rule_grants_what_a_ceiling_plainly_covers` and
  `a_pattern_the_rule_cannot_place_is_outside_every_ceiling` (`ceiling.rs`).
- `the_forge_schema_lists_every_grant_category_the_server_reads`, with
  `the_schema_census_detects_a_missing_and_an_unread_category` (`crates/sigil-mcp/src/main.rs`).

**Still open:**

- **A granted host name is not held to an address.** The runtime checks a request's host name
  against the grant, on the first request and on each redirect, and never the address it
  resolves to. A ceiling that allows `*` allows loopback, link-local and private addresses, and a
  ceiling of exact names is as good as those names' DNS. What closes it: an address rule in
  `sigil-runtime` (a filtering resolver, a check of IP-literal hosts, and a stated rule for a
  proxy that resolves the target itself).
- **A held secret is not bound to a host.** A request may ask for any secret the ceiling holds
  with any host the ceiling allows. Scheme and port are unchecked, and every `net` grant allows
  GET and POST. What closes it: a ceiling entry that binds a secret to its hosts, and a
  per-grant scheme and method.
- **The grants are not compared with what the tool's certificate says it needs.** A request may
  be granted, within the ceiling, more than its source uses.
- **A key `grants` does not have is ignored**, under every policy. It grants nothing, so it
  denies, and the envelope does not say so.
