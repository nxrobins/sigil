# Lexical generics — a generic body is its definer's code

**Status:** Implemented 2026-11-03 on branch `claude/lexical-generics`, owner decisions taken the
same day (§9). Closes the residual-risk register's SR-019 follow-up and the bound SR-018 recorded
for issue #768.
**Date:** 2026-11-03
**Authors:** drafted by Claude Code for owner review
**Provenance:** `docs/RESIDUAL_RISKS.md` SR-018 and SR-019, `tests/attack/KNOWN_GAPS.md`
"Generic functions resolve by bare name across modules" (both vectors), GitHub issue #768.

---

## 1. Summary

Before this spec a generic free function was found by its BARE name in a program-wide table, with
no `use`, visibility or ring filter, and its body was re-checked in the scope of the module whose
call created the instance. So a private generic was callable from every module across the ring
boundary, a generic body could name its instantiator's private functions, the security walks had to
take a fail-closed MEET over every module whose scope the body had touched (BUG-5b round 3), and the
instance was filed into the first module of the compilation unit, whose ring it was emitted in — so
in a two-ring program a same-ring generic call behind a first module of the other ring was refused
at emission with R007 (#768).

Six obligations replace that. A generic call resolves exactly as a non-generic call does (LG-1).
The instance body is checked in its DEFINER's scope (LG-2, LG-3), so the definer alone governs its
security walks (LG-4). The instance is named after its definer, shared by every caller, and filed
into the first module of the definer's ring (LG-5), which in a single-ring program is the module it
was always filed in (LG-6).

Nothing here is a mechanized theorem: every obligation is executable evidence, pinned beside the
non-generic twin that must produce the same verdict (SC-P4).

## 2. Context

### 2.1 What existed

- **Resolution.** `type_check/call_resolve.rs` walked a callee path through the current module's
  signatures, the `use` scope and a qualified lookup, with T155 (private) and R004 (cross-ring)
  gates — for non-generic functions only. Generics were not in the signature index; after the
  resolver gave up, `calls.rs` looked the name up in `universe.generic_fns`, keyed by bare name
  program-wide. A later module's generic of the same name silently replaced an earlier one.
- **The body re-check.** A free-fn instance body was checked under the CALLING module's
  `TypeCheckContext` and the tracker's module globals (`current_use_scope`,
  `current_module_ring`), so it saw the caller's private functions. An impl-method instance took
  the definer's signatures (CF-D9) but fell back to the checked module's `use` scope.
- **Governance.** `TypedProgram::instance_homes` recorded the definer plus every resolving scope,
  and `governing_context` took the meet. SR-019 records what the meet over-rejected: a trusted
  generic's `handle Unsafe` from an untrusted caller, a trusted module's generic impl method
  calling its own `extern` when an untrusted module instantiated it first, and first-instantiator
  order dependence on impl methods.
- **Filing.** The drain in `type_check/mod.rs` filed every instance into `modules[0]`;
  `air::lower` stamps a function with its filing module's ring; `ring_check::check_air_ring_placement`
  (R007) refuses a lowered call whose callee is in the other ring.

### 2.2 How a qualified call reaches the checker

`parse_call_expr` hands every multi-segment callee to `try_parse_actor_op_expr`, which returns an
`Expr::MethodCall` with a `Path` receiver — and, before this spec, dropped the turbofish the path
carried. `infer_method_call_expr` sees a receiver that names a module and reroutes through
`infer_cross_module_call_via_methodcall`, which rebuilds a two-segment `CallExpr`. Every qualified
generic call therefore arrived with `callee_name == "lib::pick"`, which the bare-name table missed:
`lib::pick::<i64>(1, 2)` was T062.

## 3. Findings (measured 2026-11-03)

Probes run with `sigil check --json` on the compiler before and after the change (the programs are
the inline fixtures of `crates/sigil-compiler/tests/lexical_generics.rs`):

| program | before | after |
|---|---|---|
| outer module `c` calls private inner `b::ident` by bare name, no `use` (KNOWN_GAPS vector 1) | accepted | T062, hint names `b` |
| untrusted `lib`'s generics name `host`'s private `raw` / `secret_helper` (vector 2) | accepted, both module orders | T062 ×2 |
| two modules instantiate `lib::ident` at `i64` | I013 (duplicate export `ident__i64`) | one instance, accepted |
| two modules each define `pub fn ident<T>` and instantiate at `i64` | I013 | I013 (§9.1) |
| qualified `lib::pick::<i64>(1, 2)` | T062 "undefined function `lib::pick`" | accepted, turbofish honoured |
| outer-ring single module with an f-string hole (#772) | R007 | R007, hint reworded |
| outer-ring single module using `Vec<i64>` | T060 + T132 (methods are ring-filtered already) | unchanged |

Corpus: 151 outer-ring programs across every corpus (`tools`, `tests`, `bench`, `stdlib`,
`library`, `training`); none references an inner-ring stdlib generic. Exactly one multi-module
fixture under the parity roots has a generic (`tests/reject/ring_generic_instance_other_ring.sigil`,
R007 before this spec). No tool is multi-module. The certified selfhost source is one `module tool;`
plus the ambient stdlib modules, all inner ring, and the stdlib has no generic free functions, so
no certified byte moves (LG-6, verified by the pins named in §7).

## 4. Goals and non-goals

Goals: a generic call and a generic body obey exactly the scoping rules of their non-generic twins;
a same-ring generic call compiles and runs in either module order of a two-ring program; no
single-ring byte moves.

Non-goals: per-ring copies of the pure stdlib for outer-ring tools (#772's question); a turbofish on
an associated-function path (`Type::new::<T>()`, dropped before and after); definer-qualified
EXPORT names for free-fn instances (§9.1); the selfhost's two-ring instance placement and its
cross-definer dedup (§8). *(Corrected, remediation car C5 (AF-1): "after" held until that car;
the associated-function path honours the turbofish since its second round, within the two limits
§9.1 states.)*

## 5. Design

### 5.1 One resolver for both kinds (LG-1)

`call_resolve.rs` has one entry point, `resolve_call`, returning `CallResolution`:
`FoundMono(&FunctionSig)`, `FoundGeneric { definer, def }`, `Private`, `CrossRing`, `Ambiguous`.
The generic registry is keyed by defining module, then name (`universe.generic_fns`). On a
single segment the current module's item of EITHER kind wins (a local generic shadows an imported
function and vice versa); then the `use` aliases are scanned for `pub` items of both kinds into one
candidate set keyed by module — one match passes the ring gate, two or more are N008 whatever their
kinds. A qualified path looks both maps up in the named module with the T155 and R004 gates. The
self-qualified spelling `own::f(x)` resolves like `f(x)`.

`calls.rs` resolves once before the argument loop (to pin argument slots: a resolved generic's
formals, a refused callee's nothing) and once after (CF-I7: the verdict is argument-independent).
A refused callee returns through the T155 / R004 / N008 arms BEFORE Fallback 1, so `check_bounds`,
`narrow_generic_arguments` and T150 never run on it. The instance mangle is built from the
generic's own name, never from the callee's spelling. A T062 for a bare name that some module
defines as a generic says so and names the module.

The call-site contracts — the region sink and `where region` obligations, the `@ReadOnly` gate
(T253) and the exclusivity gate (T255) — are built by `CalleeContract` from a signature OR from a
generic definition and applied to both; an unresolved callee keeps the fail-closed Global sink.

`MethodCallExpr` carries `type_args`; the parser fills them from the path and both reroutes
(`infer_cross_module_call_via_methodcall`, `try_reroute_method_call_expr`) hand them to the
synthetic `Call`.

### 5.2 The definer's scope (LG-2, LG-3)

`MonomorphTracker::enter_instance_scope(definer, mono_row)` swaps `current_use_scope`,
`current_module_ring` and `current_scope_module` for the definer's (every module's `use` scope is
recorded in `module_use_scopes` at phase 5a), installs the instance's own declared row as the
closure-inference fallback, and empties `current_expected_type` (SR-035's rule); `leave_instance_scope`
restores the frame, nesting correctly. The free-fn body is checked under a `TypeCheckContext` built
from `definer_sigs` (the definer's signatures and module name); both impl-method paths keep CF-D9's
definer signatures and gain the same frame. A definer with no registered signatures, scope or
ring is an I001 and the body sees NO signatures and an EMPTY scope — never the caller's. FAIL
DIRECTION: closed.

### 5.3 The governing context (LG-4)

`instance_homes` maps an instance, and every closure lifted while its body was checked, to its
DEFINER. `governing_context` reads the definer's ring and `#[trusted]`; a function with no entry is
governed by the module it is filed in. R008's call half holds an `extern` call inside an instance
to the definer's trust alone and names the definer; the meet, `InstanceHome` and the untrusted-subject
helper are gone. Collapsing the meet also means a trusted generic's `handle Unsafe` discharges
Unsafe arriving through a caller-supplied closure or trait impl exactly as its non-generic twin's
does. Today the only Unsafe source is an `extern`, which R008 ties to trust, so untrusted code
cannot author an Unsafe-rowed body at all; this reopens if an Unsafe-rowed intrinsic or effect
operation ever becomes callable without trust.

### 5.4 Naming, dedup and filing (LG-5, LG-6)

A free-fn instance is `{definer}::{mangled}` and the cache key is that name, so two callers at one
type share one body (which also removes the duplicate export name they used to produce). An
instance built while `state_mono_depth > 0` takes the `$state` suffix method instances take, so a
definer-keyed body is never shared between a state-routed body and a plain caller (unreachable from
source today and therefore unpinned: `state_mono_depth` rises only inside stdlib `Vec`/`Map` method
bodies on a state-rooted receiver, and no stdlib free fn is generic; §9.1 names the trigger). The
drain files an instance into the FIRST
module whose ring is the definer's; closures keep the longest-prefix rule, and with the definer as
context module that prefix IS the definer. `air::lower` and `wasm::emit` are untouched: the filing
module's ring is now the definer's ring by construction, so a same-ring call never crosses rings
after lowering and R007 is a backstop reachable from source only through a lowering-inserted call
(#772). The export name stays the bare mangle (the selfhost's export bytes).

## 6. What changes for programs

| shape | before | after | twin |
|---|---|---|---|
| bare call to another module's generic, no `use` | accepted | T062 | T062 |
| bare call to a `use`'d module's `pub` generic | accepted | accepted | accepted |
| qualified call to a private generic | T062 | T155 | T155 |
| bare or qualified call to a generic in the other ring, `use`'d | accepted or R007 | R004 | R004 |
| a generic body naming its instantiator's private fn | accepted | T062 (bare) / T155 (qualified) | same |
| an impl-method body resolving a name through the instantiator's `use` scope | accepted or E002 | T062 | T062 |
| trusted generic with `handle Unsafe`, untrusted caller | E002 | accepted | accepted |
| trusted module's generic impl method calling its own `extern`, untrusted instantiator first | R008 | accepted | accepted |
| same-ring generic call behind a first module of the other ring | R007 | accepted, instance emitted in the caller's ring | accepted |
| two callers of one generic at one type | I013 | one instance | n/a |
| `m::f::<T>(x)` | T062 | honoured turbofish | `f::<T>(x)` |

## 7. Test gates (obligation IDs cited verbatim by tests)

| ID | obligation | tests |
|---|---|---|
| **LG-1** | A generic free-fn call resolves through the same module-scoped path as a non-generic one, whichever AST shape the parser produced; T062 / T155 / N008 / R004 match the twin; the turbofish on a qualified call is kept; the call-site gates hold a generic callee. | `lexical_generics.rs` (`lg1_*`), `effect_ring_routing.rs::generic_free_fn_call_obeys_use_and_r004`, `r004_in_a_generic_body_follows_the_definer` |
| **LG-2** | A free-fn instance body is checked under the definer's sigs, actor sigs, `use` scope, ring and its own row; a caller-private or caller-imported name is T062 / T155 inside it. | `lexical_generics.rs` (`lg2_*`), `effect_ring_routing.rs::generic_body_resolves_in_its_definers_scope`, `generic_body_cannot_reach_an_instantiators_extern` |
| **LG-3** | A generic impl-method or assoc-fn body resolves single-segment callees against the definer's `use` scope only. | `lexical_generics.rs::lg3_impl_method_body_resolves_only_in_its_definers_scope`, `effect_ring_routing.rs::impl_method_body_resolves_only_in_its_definers_scope` |
| **LG-4** | An instance and every closure lifted inside it is governed by the definer's ring and trust alone. | `effect_ring_routing.rs` (the trusted-definer accepts and untrusted-definer E002 pins), `effect_ring_scope.rs::ring_routing_mirror_direction_accepts_legal_generics`, `diagnostic_messages.rs::r008_call_half_message_names_the_definer` |
| **LG-5** | Instances are named `{definer}::{mangled}`, deduped per definer, filed into the first module of the definer's ring; a same-ring generic call in a two-ring program compiles and runs in either module order. | `lexical_generics.rs` (`lg5_*`), `wasm_two_ring_indices.rs::a_generic_is_emitted_into_its_definers_ring_in_both_layouts`, `two_ring_call_indices.rs::a_generic_instance_runs_in_its_callers_ring_in_both_layouts`, `tests/compile/ring_generic_instance_in_definers_ring.sigil` |
| **LG-6** | In a single-ring program the first module of the definer's ring is `modules[0]`: MONO-0 order, the certified byte pins and the seed are unchanged. | `monomorph_differential.rs::mono0_census_pins` (`p_twomod`, `p_twomod_shared`), `pipeline_differential.rs::pin_certified_artifact_digest`, `seed_is_the_oracle_emit_of_the_certified_source`, `ag6_5_with_driver_byte_capstone`, `hb1_stub_free_executable_fixed_point`, `selfhost_backend_parity.rs::shp2_fences_hold_on_the_committed_seed` |

## 8. The selfhost and the interpreter

The selfhost compiler has no module-scope model: its signature table is program-wide and keyed by
bare name (`selfhost/typecheck.sigil`), it has no `use`/`pub` gate, and `mn_expand` appends every
instance to the first module (MONO-0). Programs production now rejects simply leave the SHP-0
accepted set. Two gaps are recorded in `docs/CLAIMS.md` §D and fixed together in the follow-up that
edits `selfhost/monomorph.sigil` and runs the seed succession ritual:

1. **Two-ring placement.** A generic program whose first module is in the other ring than the
   definer compiles in production with the instance in the definer's ring; the seed places it in
   module 0, its cross-ring call poisons (`air.sigil`, the SHP-2b pre-pass), and the program
   classifies as **Poison**, never Diverge.
2. **Cross-definer dedup.** Two modules each defining a PRIVATE generic of the same name and
   instantiating it at the same type compile in production with two bodies; the seed dedups by
   bare mangle and emits one. No committed program has that shape, and no test literal may add
   one (`crates/*/tests` literals join the SHP-0 X corpus, where it would be a Diverge row).

The Python interpreter flattens every module into one namespace and never monomorphizes; it is
run only on the certified source, which this spec does not change.

## 9. Owner decisions and what is deferred

Taken 2026-11-03: the ring rule applies to generic calls exactly as to non-generic ones (outer-ring
tools cannot reach inner-ring stdlib generics by bare name; per-ring stdlib copies stay with #772);
instances are named `{definer}::{mangled}` and deduped per definer; instances file into the first
module of the definer's ring; one coordinated landing; this spec.

### 9.1 Deferred, with the reason

- **Export names.** Two definers' generics with one bare mangle (`a::ident__i64`, `b::ident__i64`)
  share the export name `ident__i64`; the PUB shape fails closed at certification (I013, the
  certificate's export-name uniqueness rule), the PRIVATE shape compiles (§8, gap 2). The
  principled fix, `{definer}__{mangled}` export names, moves every free-fn instance's export bytes
  and the selfhost emitter, so it is a separate change.
- **A turbofish on an associated-function path** (`Type::new::<T>()`) is still dropped by the
  assoc-fn path; the module and enum-variant reroutes now carry it. *(Corrected, remediation car
  C5 (AF-1, its second round): the prior sentence said the assoc-fn path drops the turbofish. It
  no longer does. On a generic impl its type arguments bind the impl's type parameters in order,
  as a free generic function's turbofish binds its own (on an impl with none it is ignored, as on
  a free function with none), within two limits recorded in `tests/attack/KNOWN_GAPS.md`, "An
  associated function's arguments were not checked": a list shorter than the impl's type
  parameters binds the leading ones and the arguments bind the rest, where a free generic
  function's call takes its turbofish alone, so the two forms can disagree; and a type argument
  that names a type parameter of the enclosing function or impl does not resolve to it, on this
  path as on the free one, so the call is refused.)* *(Corrected, remediation car C8, its last
  commit (LA-1): since that commit such a type argument resolves to the instance's type, on both
  paths, wherever the instance fully determined it (a parameter it left undetermined stays
  unresolved, and the call refused); the first limit, the short list, stands.)*
- **#772**: an f-string in an outer-ring module still lowers to calls into the inner-ring string
  helpers and is refused with R007, whose hint now names that case instead of module order.
- **The `$state` suffix on free-fn instances** has no pin because no source program reaches it; a
  stdlib generic free fn, or user types becoming state-colourable, makes it reachable and is the
  point at which `lexical_generics.rs` must pin it.
- **The selfhost mirror** (§8).

## 10. Register and ledger

SR-018's bound is lifted and SR-019's open half closed; SR-029, SR-032, SR-034 and SR-035 are
reviewed for this change (their reopen triggers name instance filing, generic-call inference, the
instance creation key and body-entry state). `tests/attack/KNOWN_GAPS.md` "Generic functions
resolve by bare name across modules" is CLOSED. `docs/CLAIMS.md` claims 48–50 are reworded to the
definer rule and the LG obligations are cited there; `docs/SOUNDNESS_MATRIX.md` SND-EFFECT-001 and
SND-RING-001 drop the filing assumption. R007's and R008's hints are reworded in
`diagnostics/registry.rs`.
