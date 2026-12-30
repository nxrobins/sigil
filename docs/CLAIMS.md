# The SIGIL Claims Ledger

> **This file is the single authoritative statement of what SIGIL proves.** Where any other
> document, README, paper, or PR description disagrees with this one, **this one is right and the
> other is stale** — because this one is machine-checked and they are not.

## Why this file is machine-checked

Every prose claim in this project has drifted at least once. Measured, not asserted:

* The documented capstone size was **9.6 KB stale** — six spec files carried a number that no
  assertion contained.
* A prose table declared constructs "fenced, never wrong bytes"; the executable registry showed one
  of them emitting **wrong bytes**, and two others already **byte-equal**.
* The document written *specifically to stop this* went stale about its own pins **within days**.

The lesson is not "write a better document." It is that **a claim no test enforces is not a claim,
it is a hope.** So this ledger carries tags that
`crates/sigil-runtime/tests/claims_ledger.rs` enforces on every CI run:

| tag | meaning | enforced by |
|---|---|---|
| `@test:<fn>` | proven by that test; the function **must exist** in the repo | `pin6_every_claim_names_a_real_test` |
| `@thm:<Name>` | proven by that Lean theorem; the name **must be in the axiom-target census** | `pin6_every_lean_claim_names_a_censused_theorem` |
| the *unproven* marker (§D rows) | **no executable proof**; allowed, but **counted and pinned** | `pin6_unproven_claim_count_is_pinned` |
| the fenced `pins` block | every number **must equal** the owning Rust constant | `pin6_ledger_numbers_match_the_code` |

`@thm:` names are manifest-relative — `Chk.sound`, never `LambdaSigil.Chk.sound`. Being in
`proofs/lean/axiom-targets.txt` is a strong statement: the axiom gate derives its census from Lean's
*elaborated environment* and requires it to equal that file, and `soundness_contract.rs`
independently requires that file to equal the complete source-derived theorem set. So a cited
theorem provably exists, is public, sits inside the root import closure, and was audited against the
three-axiom allowlist.

The `@thm:` tag was added on 2026-08-14 after an audit found this ledger's own formal-proof rows had
drifted exactly the way §"Why this file is machine-checked" predicts: claim 26 described the Lean
manifest with an entry count that was long stale. `@test:` coupled claims to Rust tests and
left the Lean side as unchecked prose — so the Lean side drifted, in the file written to stop drift.

Adding an unbacked claim therefore requires bumping a pinned constant with a stated reason. Removing
one is a ratchet win. **The ledger cannot quietly grow claims it cannot support.**

---

## §A — The pinned numbers

Mirrored from the Rust constants; a disagreement fails the build. Never hand-edit without
re-measuring (SC-P1: pin the measured value, never the documented one).

```pins
PIN_CAP0_SRC_CHARS = 1679652
PIN_CAP0_MODULE_BYTES = 667539
PIN_CAP0_RUNNABLE_SRC_CHARS = 1680007
PIN_CAP0_RUNNABLE_MODULE_BYTES = 667893
PIN_WITH_DRIVER_SRC_CHARS = 1680487
PIN_WITH_DRIVER_MODULE_BYTES = 668238
PIN_STAGE1_CAP0_MODULE_BYTES = 667539
PIN_STAGE1_RUNNABLE_MODULE_BYTES = 667893
PIN_STAGE1_WITH_DRIVER_MODULE_BYTES = 668238
PIN_FLOOR_SRC_CHARS = 1000000
PIN_FLOOR_MODULE_BYTES = 400000
PIN4_KNOWN_DIVERGENCES = 0
PIN_AXIOM_TARGETS = 1308
PIN_DIAGNOSTIC_TEST_GAPS = 51
PIN_STRIP_LIST_ENTRIES = 6
SHP_KNOWN_DIVERGENCES = 0
SHP_EXPANDED_FLOOR = 167
SHP_IDENTICAL_FLOOR_F = 78
SHP_IDENTICAL_FLOOR_T = 180
SHP_IDENTICAL_FLOOR_X = 414
SHP_CORPUS_FLOOR_F = 215
SHP_CORPUS_FLOOR_T = 183
SHP_CORPUS_FLOOR_X = 647
SHP_IDENTICAL_KINDS_COUNT = 30
```

**Prose in §B does not restate these numbers.** Claims 26 and 29 each carried a figure that had
gone stale (a manifest size of 103 against an asserted 160; a gap count of 65 against an asserted
64), because a number written into a sentence has no owning assertion — the exact failure this
file exists to prevent, surviving inside the file itself. Measurements belong in this block, where
`pin6_ledger_numbers_match_the_code` checks them; claims cite them by name.
@test:pin6_section_b_prose_states_no_unpinned_measurement

---

## §B — What is proven

### Self-hosting / byte identity

1. **The self-hosted emitter reproduces the trusted oracle's WebAssembly byte-for-byte on the
   certified compiler source.** Stage-1 (the selfhost compiler running *as WASM*:
   `lex → parse → mn_expand → ai_encode_wasm`) emits a module hex-identical to Stage-2 (the Rust
   oracle stage chain). @test:boot_self_byte_capstone
2. **Adding a runnable pipeline entry preserves that identity.** @test:boot_self_runnable_byte_capstone
3. **The whole with-driver compiler — library + entry + a real `tool_main` — self-certifies
   byte-identically with no splice.** That `tool_main` is the GATED driver (claims 36–37): one
   artifact, not two, so the byte identity certified here is the identity of the thing that
   executes. @test:ag6_5_with_driver_byte_capstone
4. **The oracle independently accepts the certified input** (it is a real program, not a shape that
   only the shadow tolerates). @test:cap0_oracle_accepts_capstone_input
5. **An executable self-reproducing fixed point exists.** Running the selfhost-emitted runnable
   library (plus fixed raw glue) on its own source reproduces that library byte-for-byte.
   *(SUPERSEDED by claim 36 — that round trip needs a splice stub and runs the emit lane only.
   Kept because the splice path is still asserted and still green, not because it is the
   strongest form.)* @test:stage3a_executable_closure
6. **Every function in the certified input emits poison-free** — the per-function W-emit poison
   census returns exactly zero names (the 422 → 0 ratchet). @test:cap0_poison_census_ratchet
   and @test:cap0_runnable_poison_census_zero
7. **That census is not vacuous** — fed a known-poisoning construct it names the poisoned function.
   @test:pin_census_anti_vacuity

### Trusting-trust divergence detection

8. **A DDC-shaped byte-identity canary catches a self-recognizing divergent compiler**, and the
   marked compiler still functions (so detection is not merely "it broke"). *(This row's second
   compiler is the Rust oracle; claim 39 re-runs the same comparison with the frozen seed instead,
   and HB-3 states the bound that survives.)*
   @test:stage3b_ddc_honest_passes_backdoored_caught and @test:stage3b_backdoored_compiler_still_functions

### Fail-closed emit

9. **No known hole emits wrong-but-plausible bytes.** Every row of the fence registry is
   oracle-rejected, loudly poisoned, or byte-equal — never divergent. @test:pin_fence_registry_never_diverges
10. **Generic-enum method monomorphization is byte-identical**, and un-covered shapes fail closed
    rather than diverging. @test:ag6_generic_enum_method_corpus and @test:ag6_generic_enum_method_no_divergence
11. **Generic-enum instance cell sizing is byte-identical in both construct forms** (qualified and
    bare), at width-4/width-8 and with multiple type parameters, across annotations, returns,
    arguments of methods and non-generic free functions, and tuple elements, including a narrow
    literal payload stored at its instance's width (SR-032). Unresolved self-host contexts fail
    closed.
    @test:generic_unit_variant_layout_is_context_independent
    @test:ag6_6_narrow_variant_size_corpus
    @test:ag6_7_unresolved_generic_enum_contexts_fail_closed

### Anti-erosion (the pins themselves)

12. **The certified artifact cannot silently shrink** — exact size pins plus catastrophic-shrink
    floors. @test:pin_certified_artifact_size
13. **Achievement-critical self-hosting and security evidence cannot silently shrink.** Named suite
    obligations, semantic corpus floors, and claim-tag coverage protect the pipeline, emit,
    frontend, taint, capability, effect, ring, ownership, claims, soundness-contract, and
    runtime-import suites. @test:pin_semantic_evidence_manifests and
    @test:air_semantic_evidence_manifest
14. **This ledger's own machinery is non-vacuous.** @test:pin6_extractors_are_not_vacuous

### CI gating (PIN-5)

15. **`main` is protected and requires green CI.** Required status checks: `test`, `checks`,
    `solver`, `hygiene`, `interp-ddc`, `workflows-parse`, and the Lean lanes (privately the
    public development on the Lean host and the research overlay; on the public repository the
    public development's hosted twin, `lean-hosted.yml`) — enforced on admins, so no one (human
    or agent) can merge red. The required-check NAMES are pinned to the workflow jobs that produce them, and
    every workflow producing one is asserted to carry no `paths:` filter (a path-filtered
    workflow can never satisfy a required check). @test:pin5_required_check_names_match_workflow_jobs

### Content integrity (PIN-7)

16. **The certified artifact's CONTENT is pinned, not merely its size.** SHA-256 digests of all
    three certified sources AND all three oracle-emitted modules, so a change that PRESERVES
    character and byte counts can no longer pass unnoticed. Demonstrated: a zero-delta edit leaves
    the size pins green and fails the digest by name. Includes a carriage-return guard, so a CRLF
    checkout reports a line-ending problem rather than an inscrutable digest mismatch.
    @test:pin_certified_artifact_digest — instrument proven against NIST known-answer vectors and
    for same-length sensitivity by @test:pin7_digest_instrument_is_not_vacuous

17. **The strip list — the certified surface's most sensitive dial — is pinned**
    (`PIN_STRIP_LIST_ENTRIES`, §A), with the names proven non-empty and distinct. Adding a name removes a function from what is
    certified while both stages move together, so the byte capstones cannot see it. The fixed-size
    array types make the edit a compile error first. @test:pin_strip_list_length
18. **The with-driver artifact's SOURCE length is pinned**, not only its module size — it is the
    artifact that actually self-certifies. @test:pin_certified_artifact_size
19. **The pins measure exactly what the capstone certifies.** The with-driver input is built by ONE
    shared function used by both `ag6_5_with_driver_byte_capstone` and the size/digest pins, so a
    pin cannot report green about an artifact nobody certified. Previously two duplicated
    constructions with nothing enforcing they matched. @test:ag6_5_with_driver_byte_capstone

### Runtime / host boundary

20. **Every registered actor, forge, unconditional FFI, and solver-gated FFI import is classified;
    declared imports really link, unknown imports fail closed, and the shared behavioral probes have
    zero unexplained drift.** This is import-totality plus bounded differential evidence, not a claim
    that every model-specific operation has identical semantics.
    @test:host_import_manifests_are_total_over_linker_registrations
    @test:declared_host_imports_really_link_and_unknown_imports_fail_closed
    @test:rtc_runtime_differential_census @test:rtc_import_set_is_fenced
21. **Forge-side actor/capability operations trap rather than silently no-op**, and reject hostile
    arguments. @test:rtc_forge_traps_actor_and_cap_ops and @test:rtc_actor_ops_reject_hostile_args

### Solver

22. **The Z3 surface is exactly the declared fragment** (set equality, not containment), and the
    guard's dispatch sites are isolated. @test:observed_fragment_matches_the_inventory_manifest and
    @test:fragment_guard_imports_are_isolated

### Formal proofs

23. **The λ-SIGIL fixture ids match an in-repo expected-id list, the Lean obligation-id set is
    pinned, and every id in their union has an explicit side classification and reason** — drift or
    an unexplained difference fails. This is deliberately NOT a 1:1 Rust↔Lean correspondence: some
    Lean rules map to solver-lane fixture families, and some mechanisms exist on only one side.
    The higher-order E001 pair and the explicit-`trap` accept are shared ids tied to the same
    program on both sides (a closure applied under a row that omits / declares its effect; a
    function whose body is `trap`, called); the direct-call E001 fixtures and the value-position
    `trap()` reject are classified Rust-only, and fuel exhaustion / bounds failure are unpairable
    because the core calculus has no fuel counter and no arrays.
    *(Corrected, task #254: the prior claim said the two lists "match". They do not — the test that
    "backed" it never read Lean.)*
    @test:fixture_ids_match_expected_ids @test:lean_obligation_ids_are_pinned
24. **The production security pipeline has an explicit ordered typed-pass manifest, and its complete
    resolve, type, security, desugar, lower, capability, ownership, memory, fuel, runtime-spec, and
    Wasm sequence is pinned against deletion or reordering.**
    @test:compiler_security_pipeline_is_complete_and_ordered
25. **Production ownership state is propagated over AIR control flow.** A move or live borrow on any
    reachable predecessor is visible at joins and loop back-edges; returning paths do not flow into
    sibling continuations. O007 uses the same consuming-site census as O001 rather than a spawn-only
    special case. @test:own0_cfg_move_state_is_propagated
    @test:own0_cfg_borrow_state_is_propagated @test:own0_oracle_pins
26. **The Lean axiom audit covers exactly every declared theorem.** A committed manifest
    (`PIN_AXIOM_TARGETS` entries, §A) drives elaboration against an exact three-axiom allowlist; an
    independent Rust census derives the theorem set from source and rejects target deletion,
    addition, duplication, or drift. Two further fences close the ways a theorem used to escape that
    census: the manifest is compared against a census derived from Lean's *elaborated environment*
    (so any declaration syntax the text scraper cannot parse is still covered), and every file
    outside the root import closure — which the environment census cannot see — is required to
    declare nothing provable at all.
    @test:lean_axiom_gate_covers_every_declared_theorem
27. **Capability sinks deliberately require the capability type's full authority mask.** Callee
    bodies do not infer or weaken that contract; a narrowed three-authority capability is rejected
    while its full-authority twin is accepted. @test:cap_sink_contract_is_deliberately_full_mask
28. **Known unsupported self-host taint contexts reject explicitly.** A tuple let under a nonpublic pc,
    guarded matches, actor/spawn boundaries, closure-value taint, a function naming more `alloc`
    regions than the shadow's region mask holds, a type alias, any shape the heap-floor typing
    cannot classify at a non-public label, a call whose callee the shadow cannot name (a `grant`
    of a closure held in a local included) or whose summary it cannot decide while a label (an
    effect operation's parameter label included) makes the summaries live, a region body outside
    the scalar-only rule, a `?` on a non-public operand (production's conditional return, whose
    sink and continuation this walk does not carry), and unknown syntax emit
    `SH_TAINT_UNSUPPORTED`; the
    composed self-host compiler treats that verdict as a taint-stage rejection. (Control-flow
    joins, nonpublic early exits (since W8 also the label an exit inside a loop carries to the next
    iteration and past the loop, and since F2 the label a `break` carries to the loop's next
    iteration) and the M6 region model are MODELLED since SHP-5a and pinned exact
    against the oracle on fixtures and on a generated join surface; all-public tuple lets are exact
    because the oracle desugars them pre-taint. The `split`/`draw` quantity rule and the
    intraprocedural heap floors are MODELLED since SHP-5c-1, the call-site summaries since
    SHP-5c-2 and the slot intrinsics and region statements since SHP-5c-3 — a region body admitted
    by the scalar-only rule in place of production's escape lattice — each pinned on a reject and
    a clean twin; a closure's value is the lub of its captures and a call through a closure-typed
    local checks every argument against Public since SHP-7a, the program-wide bound such a call
    applies still refused while the summaries are live. Since the FG-1 review the shadow also
    decides the two walks whose diagnostics production otherwise discards, an assignment target's
    index walk and a `while` guard's re-evaluation at the loop head, as production does: by
    whether the walk checked a `?`, pinned against production's code sets on both walks and on
    their `?`-free fences.)
    @test:sh_taint_unsupported_shapes_are_explicit
    @test:boot1_unsupported_taint_shape_fails_closed
    @test:sh_taint_region_overflow_is_explicit
    @test:sh_taint_reject_matches_oracle
    @test:sh_taint_accept_is_clean_both_sides
    @test:sh_taint_program_bound_sites_refuse_only_while_live
    @test:sh_taint_try_operand_beyond_the_refusal
    @test:sh_taint_function_exit_inside_a_loop_matches_the_oracle
    @test:sh_taint_try_reports_a_discarded_walk_like_production
    @test:sh_taint_break_reaches_the_next_iteration_like_the_oracle
    @test:joinmodel_surface_agrees_exactly
29. **The diagnostic security surface is measured and drift-pinned.** The census distinguishes
    registration, active production references, direct test references, dedicated fixtures, and
    self-host shadows; its direct-test backlog (`PIN_DIAGNOSTIC_TEST_GAPS` codes, §A) and two
    compatibility aliases are exact manifests rather than hidden omissions.
    @test:diagnostic_security_surface_is_censused
30. **Malformed ownership AIR fails closed without panicking.** Before dataflow, the verifier
    rejects duplicate block IDs, missing entries, and every missing direct or structural CFG
    reference, including unreachable blocks, branch merges, and dispatch exits.
    @test:malformed_air_cfg_fails_closed_without_panicking

### Absolutes on the selfhost side

31. **Stage-1's own output size is pinned absolutely, not merely transitively.** The six pins in §A
    measure the *oracle*: `pin_module_bytes` calls `oracle_compile`, so the selfhost side was
    reachable only through each capstone's `shex == ohex`. Three further pins measure the
    SELFHOST-emitted module directly, at the point each capstone already holds it — so a weakened
    or deleted equality assertion can no longer leave Stage-1's size unpinned, and moving both
    stages together now requires repinning both sides with their own stated reasons.
    @test:boot_self_byte_capstone @test:boot_self_runnable_byte_capstone
    @test:ag6_5_with_driver_byte_capstone
32. **The self-certified with-driver artifact is a real WASM module — it validates and compiles.**
    Byte-identity between two emitters is a statement about agreement, not about wellformedness:
    both stages emitting identical garbage satisfied every prior assertion. The module is
    constructed; two mutants invalid by construction (a broken magic header, and a truncation one
    byte inside the final section) are rejected, so the check is not vacuous. Its execution is
    claimed separately (claims 36–37). @test:ag6_5_with_driver_byte_capstone

### Proof-to-implementation bridges

33. **The λ-SIGIL taint obligations are consumed by the implementation.** Every id in
    `TaintSafety.lean`'s M-T4 table is paired with a `.sigil` fixture whose SIGIL verdict is asserted
    on the {T001, O001} surface — four rejects emitting exactly their headline code, four accept
    twins emitting none, each twin isolating the single property that made its reject illegal (a
    public-guarded branch of the same shape as the secret-guarded one; two declassifies through two
    caps against two through one). The id sets are required **equal in both directions**, so a new
    Lean obligation with no fixture and a fixture claiming an unproved correspondence both fail by
    name. This bridges VERDICTS, not mechanisms: the calculus is first-order while the Rust pass is
    interprocedural, and the shared scope is sink-safety.
    @test:lean_taint_obligation_ids_match_the_rust_half @test:taint_differential_verdicts_match
    @test:taint_corpus_carries_both_verdicts

### The checked capstone (HB-2's first clause retired)

34. **The certified artifact is checked by a seven-gate chain built from its own gate sources, and
    the module emitted behind those gates is byte-identical to the oracle's.** The composed
    Stage-1 tool — whose `sh_compile` body is nr → tc → ring → effect → taint → cap → own → emit,
    each gate short-circuiting — runs over `cap0_input`, which contains every gate's source, so
    the run is the gates checking themselves. The *executing* binary here is a test-side tool the
    oracle builds from the same gate text, not the artifact itself; claim 36 is the form where
    the artifact's own `tool_main` drives the chain.
    Each gate enforces its parity-covered code subset (the discipline all seven now share; tc was
    the one gate consuming a raw stream, and its multi-module walk was FIXED en route — before
    that fix its green over the multi-module artifact was vacuous, caught by the mutant suite
    below). @test:hb2_checked_byte_capstone
35. **That OK is a verdict, not sleep.** Five per-gate mutants — a minimal violation injected into
    the certified artifact — each reject at their gate carrying their headline code (nr N007, tc
    T041, taint T001, cap C003, own O001; the assertion is that the code is PRESENT in that gate's
    stream, not that it is alone there), through the capstone's own entry point, and — since the
    sweep of 2026-08-01 — through the executed artifact's entry point as well. Ring and effect have
    no injectable mutant: their registration is module-attr-gated and the artifact's modules carry
    no ring attr. That exemption is a documented census in the test's own comment rather than an
    assertion; what is executable is the composed-pipeline witness `boot1_every_gate_fires` and the
    corpus rows of claim 37. A genuinely-undefined callee rejects at the tc gate
    with T062 (the shadow resolves intrinsic calls and bare unit-variant values, so T060/T062 are
    enforced; the emit's `!!` poison remains the last-line backstop for shapes still outside the
    covered projection). @test:hb2_checked_capstone_mutants_reject
    @test:hb2_unknown_callee_rejects_at_tc @test:hb1_executed_artifact_rejects_mutants

### The stub-free gated fixed point (HB-1 retired to lineage)

36. **The with-driver artifact, EXECUTED on its own source, accepts it through its own gate chain
    and reproduces its own bytes — no splice, no glue, a real `tool_main` driving the full
    `sh_compile` chain.** F(source(F)) = `OK:` + hex(F): the executed body is ingestion → lex →
    parse → mn_expand → nr → tc → ring → effect → taint → cap → own → emit, the same chain the
    checked capstone certifies (claim 34), now inside the artifact itself rather than a test-side
    tool. Precisely: this test asserts an `OK` verdict and byte equality — that every gate FIRED
    is claim 37's corpus and the mutant witness in claim 35, not this row. The same executed
    artifact is a working COMPILER, not an echo chamber: fed one different covered program it
    emits exactly the oracle's bytes for THAT program and not its own. Claim 5's splice-stub round
    trip and the intermediate emit-lane driver are both superseded by this gated form. The source
    it certifies is harness-assembled (library + entry + driver), not a committed `.sigil` file.
    @test:hb1_stub_free_executable_fixed_point
    @test:hb1_executed_artifact_is_a_compiler_not_an_echo
37. **The gates FIRE in the executed body.** The executed artifact, fed the whole boot corpus,
    agrees with the composed test-side pipeline EXACTLY — accepts as `OK:<hex>`, rejects at the
    same gate with the same detail string — and the corpus's reject rows cover every gate,
    including ring and effect, which the append-mutant suite (claim 35) structurally cannot fire
    on the unringed artifact; a closing assertion pins that all-seven corpus coverage (a guard on
    the corpus, not on the artifact — per-row assertions are what the artifact must satisfy).
    A driver that routed around any gate would accept that gate's reject row and fail the
    differential. Accepts are checked against the ORACLE's bytes for each program, so an emit that
    poisoned to the `!!` sentinel cannot pass as a compile, and rejects must carry a real code
    rather than an empty stream or the fail-closed unsupported verdict. Four further rows place a
    violation in a program's SECOND module — the shape that made the tc gate vacuous in #682, and
    the one the rest of the corpus does not exercise.
    @test:hb1_executed_artifact_runs_the_gates
    @test:hb1_multi_module_rejects_fence_the_vacuous_gate_class

### The committed seed (lineage)

38. **The repo carries the compiler as a committed, digest-pinned SEED, and CI proves the seed
    regenerates itself.** `seed/sigil-seed.wasm` must be byte-identical to the oracle's emit of
    the certified source (a moved source without a same-PR succession fails), and EXECUTING the
    committed seed on that source must reproduce the seed byte-exactly. Stated exactly: while both
    tests are green the committed bytes and the freshly-oracle-compiled module are the SAME bytes,
    so this is not a new byte-level property over claim 36 — what it adds is **persistence and a
    checked lineage record**: the artifact survives in the repo, and `seed/PROVENANCE.md`'s newest
    row must describe it (source digest, seed digest, byte count). Succession is a fenced ritual,
    not CI: the next seed is written from the OLD seed's own output only after that output is
    asserted byte-equal to the oracle's emit (agreement in the Wheeler/DDC sense). When the
    certified source changes what the compiler EMITS, the old seed's output applies the old rule
    and cannot agree; the ritual then takes one more stage — the compiler the old seed built
    compiles the certified source again, and THAT output must agree with the oracle and be its own
    fixed point — so lineage still passes through the old seed. One such emitter-rule succession
    has been committed (2026-09-02, export hygiene); the ritual's unarmed verify mode recomputes
    the committed lineage and writes nothing.
    @test:seed_is_the_oracle_emit_of_the_certified_source @test:seed_self_regenerates
    @test:seed_provenance_row_matches_the_committed_seed
39. **The DDC's second compiler is the frozen seed, not the Rust oracle.** The committed seed
    compiles the DDC input itself and delivers the verdict: the honest selfhost emitter agrees
    with it byte-for-byte (clean bill), and the backdoored A′ diverges by exactly the benign
    marker (caught). Stated directly as the DDC conclusion: two compilers written in **different
    languages and frozen at different times** — the Rust oracle, hand-written and built by rustc,
    and the seed, written in SIGIL and executing as WASM — produce identical bytes for the same
    source, and that equality is not trivially satisfiable (A′ fails it under the same
    comparison). It is genuinely exercised: the DDC input is a DIFFERENT source from the one the
    seed is pinned against, so the seed computes rather than replays. **Scope, stated exactly:**
    their PROVENANCE is not different — the seed is oracle-built and claim 38 re-asserts it equal
    to a fresh oracle emit on every run. No `oracle_compile` adjudicates, and no rustc-built
    *compiler* produces either compared value; the seed side is committed bytes, though the
    wasmtime host executing them is Rust, and the honest side's BINARY is still built by the
    oracle from SIGIL source at test time (Rust's surviving bootstrap role, HB-2). The comparison
    is therefore a FROZEN SIGIL compiler against a FRESHLY-BUILT one, not an oracle-free pipeline.
    HB-3 states what that does and does not buy.
    @test:stage3b_ddc_second_compiler_is_the_seed
    @test:stage3b_seed_and_oracle_agree_on_the_ddc_input

### A second implementation (the DDC residue)

40. **An implementation whose lineage does not pass through the Rust oracle reproduces the
    committed seed byte-for-byte.** `interp/` is a SIGIL interpreter written in Python: no Rust,
    no build step, no third-party packages, and no code ported from `crates/sigil-compiler/`. It
    takes the certified source as INPUT — its composition digest-verified against the same pin the
    Rust side carries, machine-checked equal — and runs it through the real `selfhost/*.sigil`
    lexer, parser, monomorphizer, the `sh_compile` gate chain and the emitter, plus the stdlib's
    own `str_concat` / `str_join` / `str_itoa` / `str_bytes_eq` executing over a modelled linear
    memory. It emits a module whose SHA-256 equals `seed/sigil-seed.wasm`'s exactly. **This test
    observes no individual gate** — it asserts an `OK` verdict and byte equality; that the gates
    FIRE is claim 37's corpus and claim 35's mutants, and on this artifact ring and effect are
    structurally inert (module-attr-gated, and the certified modules carry no ring attr), the same
    disclosure claim 35 already carries. It runs in
    minutes, not hours — throughput figures are machine-dependent and deliberately not claims.
    A Thompson backdoor in the seed's BINARY — logic absent from its source — would make these
    differ. **Stated exactly**, because the looser reading is an overclaim: the program the
    interpreter loads is parsed from the digest-verified `S` itself — not from the source files it
    was composed out of, which would be a strict superset carrying six stripped functions the pin
    never covered — but it calls `lex`/`parser_parse`/`mn_expand`/`sh_compile` directly rather than
    through the artifact's own `tool_main`, and `Vec` is substituted (HB-3 bound 2). The artifact
    under test is read only AFTER the emission exists, so "the seed is never an input" holds by
    construction rather than by review. **The witness is an INPUT-MUTATION probe**: a perturbed
    `S` must emit different bytes, so an implementation that replayed stored bytes would fail even
    though the verdict alone cannot tell the two apart. Two earlier witnesses were vacuous with
    respect to the verdict and both were defeated by the same stub — one hashed a tampered seed
    against itself, the other compared the emission against a tampered seed, which can never fire
    on a passing run since `tamper(seed) != seed` by construction. HB-3 states what this does and
    does not establish.
    @test:interp_ddc_reproduces_the_committed_seed
    @test:interp_certified_digest_matches_the_rust_pin
    @test:interp_ddc_lane_is_wired_in_ci
41. **That interpreter agrees with the oracle layer by layer, not merely at the end.** A fixture
    corpus is compared at four layers — token encoding, parse-tree encoding, name-resolution
    encoding, and the whole compiler's frozen protocol (emitted WASM for the accepting fixtures, a
    reject verdict for the rest) — with ANY disagreement failing the run and a separate ratchet
    floor catching checks that silently stop being compared. Both sides run the same
    `selfhost/*.sigil` modules, so a disagreement is an
    interpreter-semantics bug rather than a difference of opinion about the language. The answer
    key is generated and kept current by the Rust side (a normal test recomputes every entry, so
    it cannot go stale), and the harness proves it can fail by requiring a perturbed source to
    produce a different encoding. The comparison RUNS as a named test in the required lane —
    the tags below previously named only the Rust-side key checks, which never invoke the
    interpreter at all.
    @test:interp_differential_agrees_layer_by_layer
    @test:interp_golden_is_current @test:interp_golden_is_not_vacuous

### Mechanized core soundness (Lean)

42. **The core soundness theorems are mechanized, censused, and audited under the three-axiom
    allowlist.** Type soundness — no configuration reachable from a well-typed program is stuck —
    is `@thm:type_soundness`, built on preservation (`@thm:preservation`). Capability safety — a
    well-typed program never exercises authority outside its declared ceiling — is
    `@thm:capability_safety`. Effect safety — only effects in the declared row escape a well-typed
    program — is `@thm:effect_safety`. Taint noninterference — a well-typed program never writes a
    value to a sink below its taint label — is `@thm:taint_noninterference`. Every name is in the
    censused manifest (claim 26), so each provably elaborates, is public, and was audited against
    the three-axiom allowlist. §D's bound governs the reach: these theorems model the calculi, not
    the shipped checker code.

43. **Every successful production compilation has passed the exact model-9 Lean CSIR occurrence
    verifier, including its complete retained-v8 joint decision.**
    Three typed-program walks remain exhaustive over every statement and expression constructor,
    and an exhaustive post-desugar AIR match emits a resolved semantic section. The canonical
    bounded CSIR contains a semantic manifest, functions, typed SSA values, blocks, instructions,
    variable-length contiguous operand records, numeric destinations and references, plus the v6
    obligation records, taint seeds, monotone edges,
    capability origins/derivations, authority and slot meets, branch/fallthrough and loop-edge
    markers, signed quantity cells, normalized literal-RHS difference constraints, mandatory
    split/draw guard links, Public amount sinks, sinks, CT uses, and release stages,
    Version 8 appends declarative label/flow contracts, capability-type declarations, exact
    refinement facts, runtime-guard declarations, and instruction policy classes. It contains no
    Rust-computed taint label, capability-legitimacy verdict, derived authority mask, affine
    verdict, or relational-policy claim. Model 9 wraps those exact v8 bytes with canonical host,
    FFI, actor, and function-root occurrence declarations. The compiler calls the statically linked
    Init-only `OccurrenceKernel.exportedVerify`, which first runs
    `SemanticKernel.verifyProgramWithRawSemantics` over the retained prefix and then derives v9
    semantic/dataflow, structured-region, invocation, and boundary facts, at the shared compiler
    choke point. The versioned `PLC-2026-09-07` production Lean composition profile pins this
    typed-program/AIR-to-CSIR abstraction relation to theorem names, positive and negative
    canaries, and exact production gate tokens. The declaration decoder is a separate
    non-authorizing API. Only a zero production v9 verdict constructs a model-9
    `FormalSecurityReport`;
    malformed projection, initialization failure, or disagreement is I013. The verifier's joint
    local-obligation implication is `@thm:Combined.joint_security_of_verified`. Certificates are schema v9 and
    execution compares the complete freshly re-derived report; absence or CSIR/checker/model drift
    is R819. Version 8 rejects inconsistent semantic counts, ownership/ID duplication,
    noncanonical owner order, empty or unterminated blocks, malformed destinations,
    noncontiguous operand slices, wrong instruction arities or operand order, and missing or
    cross-function CFG/function references. The retained v6 layer computes cyclic taint/pc-taint fixed points in Lean and checks every accepted
    edge as a post-fixed-point constraint; `@thm:Combined.graphLabels_least` proves the worklist
    result is below every independent solution, while `@thm:Combined.graph_verifier_sound_and_complete`
    relates the executable decision to the graph judgment over those least labels.
    `@thm:Combined.capability_verifier_sound_and_complete` relates the executable ordered
    capability derivation to its judgment: origins, restriction/split/draw BV32 propagation,
    control-flow meet, slot authority meet, sinks, and release-capability kinds are checked from
    Lean-produced states rather than Rust legitimacy flags or final masks. Empty slot takes remain
    accepted guarded runtime traps: the verifier checks any possible successful continuation at
    the slot ceiling, while the runtime produces no child on the empty path.
    `@thm:Combined.path_affine_verifier_sound_and_complete` relates the executable path-aware
    consumption state machine to its judgment: mutually exclusive `if`/`match` arms start from the
    same snapshot, only fallthrough arms reach the may-consume join, capability φ-results remain
    unavailable if any represented arm consumed its candidate, repeatable loop edges preserve
    loop-head origins, and `break` consumption reaches the loop-exit join. The v6 quantitative
    classifier is sound and complete for the emitted literal-RHS, zero-anchored fragment:
    `@thm:Combined.difference_classifier_sound_and_complete_of_nodes` derives its edge-shape and
    implicit-i64 premises from canonical, quantitatively well-formed records, while
    `@thm:Combined.unsupported_cross_cell_constraint_rejects` pins unsupported cross-cell input as
    malformed. Guard presence and successful transition conservation are also proved.
    The v8 verifier directly computes least taint and pc-taint over semantic SSA/CFG records. Rust
    gives reassigned AIR names security-only SSA versions, inserts predecessor-compressed phi
    records at reachable joins, and marks type-proved unreachable exhaustive-match fallthroughs;
    Lean checks the resulting envelope and applies structured branch/loop pc restoration. It then
    checks label/flow contracts, state/output sinks, T020--T029/T031--T033 policy classes, direct
    assignment/return/call/state-result T030 CT-source rules, Public quantity operands, required split/draw guards,
    release stages, capability type identities, and local
    BV32 attenuation shapes. `@thm:Combined.v8_semantic_verifier_sound_and_complete` relates that
    executable decision to `V8SecurityJudgment`. `SemanticSecurity.lean` decodes that production
    suffix into the unsanitized deterministic security-event machine; release events carry exact
    site, stage, and payload. `@thm:Combined.Semantic.state_well_formed_preserved` covers every raw
    constructor. `@thm:Combined.raw_secretCT_static_safe_of_v8_verified` proves that exact native
    acceptance supplies the decoded premise; `@thm:Combined.raw_secretCT_step_lockstep_of_v8_verified`
    and the claim-surface
    `@thm:Combined.RawClaimSurface.secretCT_delimited_release_trace_equality` therefore make the
    equal-length raw SecretCT result production-facing. A transitive elaborated-environment audit
    rejects any dependency of that corollary on a sanitized or assumed-policy symbol and includes
    a planted fail-closed self-test. Dynamic closure calls now conservatively propagate caller pc,
    selector, argument, and return edges to every possible target; the direct-call-only mutant is
    theorem-breaking. The linked relational decision also distinguishes ordinary early returns
    from non-Public control: a non-Public arm may trap, but a successful exit must occur only after
    a verifier-derived Public continuation. For flat matches, only the enclosing wrapper exit
    restores pc-taint; an inner test's else/catch-all target is not a post-dominator. The
    legacy-accepted early-output mutant and a linked catch-all escape mutant now fail at their
    enclosing control sites. Type-proved unreachable AIR fallthroughs are encoded as traps rather than successful
    halts, and a halt in a callee reached below a non-Public caller pc is rejected at the callee
    site; both mappings have structural or linked-native regression fences. The v9 occurrence
    decision has an instruction-indexed declarative surface:
    `@thm:Combined.V9.OccurrenceKernelSecurity.v9_occurrence_verifier_sound_and_complete`. Its accepted
    analysis carries least semantic labels, the ranked local transfer postcheck, and the closed
    invocation graph. Destination writes use the join of invocation and local occurrence; FFI
    checks cover every actual argument and the exact declared occurrence; state writes use the
    owning function's state contract rather than a global equal-offset join; and every actor opcode
    is conservatively Public while the raw machine exposes it as a boundary event. Root return
    occurrence is checked at the stable external function boundary, not at whichever internal
    return instruction private control selects. Those unary verifier facts are now connected to
    the actual raw call/return machine by
    `@thm:Combined.V9.PublicBisimulationSecurity.raw_public_weak_bisimulation_of_v9_verified`.
    The theorem constructs its finite weak alignment internally by strong induction over the sum
    of two independently sized successful executions. It handles matching Public steps,
    independently long structured private regions, direct and closure calls, recursive
    activations, per-site external inputs, genuine internal and top-level returns, and repeated
    releases without accepting a caller-supplied alignment or relational policy. Complete release
    equality retains every site, stage, payload, occurrence, and order; the proof derives the
    Public-occurrence subsequence used during stuttering rather than assuming per-step release
    alignment. The pinned production corollary
    `@thm:Combined.RawClaimSurface.public_delimited_release_noninterference` therefore gives, for
    separate successful-run fuel budgets, equality of the full `publicProjection` and the ordered
    Public output/boundary trace. Ordinary-Secret timing, control, address, allocation, and cost
    equality are deliberately outside that result and remain distinct from the equal-length
    SecretCT trace theorem. The complete Public proof dependency closure participates in the
    checker-source fingerprint, so its change requires certificate re-derivation through R819.

    APC-1 independently checks local AIR read/write renaming and CFG transfers against emitted
    records. The linked transfer kernel additionally checks phi witnesses against final model-9
    bytes; `@thm:Combined.Projection.accepted_bytes_preserve_paths` proves preservation of every
    extracted finite transfer path. Rust extraction completeness, unreachable-path justification,
    opcode/metadata semantics, local-read serialization, and execution remain SR-017 assumptions.
    @test:projection_accepts_source_branches_loops_and_reordered_blocks
    @test:projection_rejects_missing_branch_and_backedge_inputs_even_when_plan_agrees
    @test:projection_native_checker_rejects_mutated_phi_records_and_witnesses
    @test:projection_refuses_truncated_oversized_and_unknown_certificate_shapes

    This is not yet the retirement boundary. `PLC-2026-09-07` closes the current shipped-checker
    composition boundary by requiring each production-facing obligation to name its abstraction
    relation, Lean theorem set, executable canaries, and gate tokens. The retained Rust/Z3 gates
    remain mandatory while source/AIR/Wasm adequacy remains SR-017. The relational machine is a
    security abstraction, and tagged cross-platform zero-disagreement evidence has not yet been
    recorded; the committed v9 evidence record remains explicitly non-retirement-eligible.
    Local accepted-corpus parity includes the committed JSON library. Private source helpers are
    represented as internal role-zero semantic functions and are not exposed as Wasm exports;
    the resulting intentional byte changes are pinned by the regenerated parity manifest.
    @test:every_successful_compilation_has_fresh_formal_evidence
    @test:formal_report_and_csir_fingerprint_are_deterministic
    @test:semantic_literal_payload_changes_the_csir_fingerprint
    @test:declaration_success_does_not_authorize_an_occurrence_boundary_violation
    @test:production_v9_rejects_actor_send_in_secret_loop_header
    @test:production_v9_preserves_the_pure_secret_loop_header_twin
    @test:production_v9_enforces_actual_ffi_arguments_against_the_bound_profile
    @test:gate_cert_rejects_changed_host_occurrence_metadata_as_r819
    @test:ci_keeps_production_v9_and_release_enforcement_commands
    @test:json_library_retains_its_committed_acceptance
    @test:private_source_helpers_are_callable_internally_but_not_wasm_exports
    @test:linked_lean_accepts_canonical_v8_semantic_envelope
    @test:linked_lean_rejects_wrong_v8_semantic_constructor_count
    @test:linked_lean_rejects_noncontiguous_v8_operand_slice
    @test:linked_lean_rejects_missing_v8_cfg_target
    @test:linked_lean_rejects_v8_without_a_semantic_manifest
    @test:planted_bad_authority_is_rejected_by_linked_lean
    @test:linked_lean_derives_transitive_taint_instead_of_trusting_a_sink_label
    @test:linked_lean_derives_bv32_attenuation_instead_of_trusting_a_mask
    @test:linked_lean_slot_take_uses_the_meet_of_put_authorities
    @test:linked_lean_accepts_a_guarded_empty_slot_take
    @test:linked_lean_empty_slot_take_still_enforces_the_ceiling
    @test:slot_take_on_empty_traps_unreachable
    @test:linked_lean_accepts_one_consumption_in_each_exclusive_arm
    @test:linked_lean_rejects_two_consumptions_on_one_path
    @test:linked_lean_rejects_use_after_a_may_consume_join
    @test:linked_lean_rejects_consuming_a_loop_head_capability_on_a_back_edge
    @test:linked_lean_accepts_a_single_consumption_on_a_break_exit
    @test:linked_lean_carries_break_consumption_to_the_loop_exit
    @test:exclusive_branches_may_each_consume_the_same_capability
    @test:use_after_a_may_consume_join_keeps_the_source_level_o001
    @thm:Combined.loop_backedge_taint_rejects
    @thm:Combined.loop_backedge_consumption_rejects
    @thm:Combined.loop_backedge_mutant_readmits_repetition
    @thm:Combined.missing_pc_join_mutant_readmits_violation
    @thm:Combined.empty_slot_take_accepts_guarded_continuation
    @thm:Combined.empty_slot_take_still_enforces_authority_ceiling
    @thm:Combined.capability_forgery_rejects
    @thm:Combined.capability_mask_mutant_readmits_violation
    @thm:Combined.alternative_path_consumption_accepts
    @thm:Combined.same_path_double_consumption_rejects
    @thm:Combined.canonical_semantic_envelope_accepts
    @thm:Combined.wrong_semantic_constructor_count_rejects
    @thm:Combined.missing_cfg_target_mutant_rejects
    @thm:Combined.noncontiguous_operand_mutant_rejects
    @thm:Combined.wrong_instruction_arity_mutant_rejects
    @thm:Combined.semantic_dispatch_policy_accepts
    @thm:Combined.missing_semantic_dispatch_policy_rejects
    @thm:Combined.policy_on_unconditional_jump_rejects
    @thm:Combined.public_ct_source_accepts
    @thm:Combined.missing_ct_source_policy_rejects
    @thm:Combined.internal_ct_source_rejects_t030
    @test:linked_lean_rejects_v8_block_without_a_terminator
    @test:linked_lean_rejects_v8_reordered_owner_records
    @test:linked_lean_rejects_v8_reordered_sibling_values
    @test:linked_lean_rejects_v8_reordered_sibling_blocks
    @test:linked_lean_rejects_v8_terminator_destination
    @test:linked_lean_rejects_v8_wrong_operand_order
    @test:linked_lean_rejects_v8_cap_restrict_without_mask
    @test:linked_lean_rejects_v8_cap_restrict_over_copy_values
    @test:rust_and_lean_wire_opcode_tables_are_identical
    @test:linked_lean_enforces_direct_t030_ct_source_policy
    @test:package_certificate_nested_unknown_fields_fail_closed
    @test:parity_manifest_matches_the_committed_rows
    @thm:Combined.use_after_may_consume_join_rejects
    @thm:Combined.divergent_arm_does_not_poison_join
    @test:gate_cert_missing_formal_report_emits_r819
    @test:gate_cert_tampered_csir_fingerprint_emits_r819
    @test:production_lean_composition_profile_is_complete_and_drift_pinned
    @test:production_lean_composition_profile_keeps_public_claims_bounded

44. **Malformed generic-call and taint-recovery shapes reject diagnostically instead of aborting.**
    The established generic-call acceptance surface is unchanged, including its certified-selfhost
    parity. If recovery produces a monomorphized call whose positional counts disagree, the public
    partial-typed-program interface remains safe for diagnostic aggregation: taint analysis visits
    every supplied argument, rejects missing targets and positional-count mismatches with I013, and
    never truncates a mismatch into an accepted verdict. A source fence prevents always-on
    panic/assert/unwrap primitives from being reintroduced into this user-reachable pass.
    @test:every_wrong_generic_call_arity_is_i013_not_an_abort
    @test:malformed_partial_typed_call_fails_closed_in_taint
    @test:taint_checker_source_has_no_release_abort_primitives

45. **The production formal verifier retains bounded large-envelope coverage.** The real self-host
    trio projects several hundred thousand CSIR records and must pass the exact linked Lean verifier
    within two fail-closed bounds that have different owners. The tight one is the isolated scaling
    canary, `SELFHOST_TRIO_CANARY_MS` (seven seconds, re-baselined from five on 2026-10-04 and
    from six on 2026-11-01 on the measured runner distribution and per-node cost its doc comment
    records): the `Formal verifier scaling canary` step
    runs the canary test alone with `SIGIL_CORPUS_SCALING_CANARY` set, so its wall clock measures the
    verifier and nothing else, and a malformed arming value panics rather than disarming. The wider
    one is the corpus extractor's drop bound, `VALIDATE_BUDGET_MS` (thirty seconds): it exists to
    bound a hung compile and is asserted by the same test in every lane, armed or not, because a
    timeout there drops every self-host idiom from the corpus. They are separate on purpose — the
    parallel workspace lane's load once pushed the trio past five seconds while the isolated step
    passed, and widening the drop bound to fix that must not loosen the canary. A separate structural
    canary (`lean_kernel_caches_whole_program_indexes_outside_inner_loops`) remains the pattern-level
    detector and rejects the measured regression patterns: rebuilding graph adjacency per cell;
    rescanning every semantic record for owners, references, or policy masks; using linear
    visited-list membership inside structured-CFG traversal; and materializing the dynamic
    closure×function taint-edge product. It also forbids reconstructing the complete decoded
    semantic machine once per output, and pins shared semantic indexes/labels, compact
    dynamic-call summary cells, cached decoded/occurrence-raised machines, and bounded
    tail-recursive operand traversal. The canary has an
    explicit command in a required CI lane, and another test
    prevents that command or its arming line from disappearing. This is regression evidence for the measured fixture
    and known bug classes, not an asymptotic proof or a claim that all two-million-record inputs
    finish within seven seconds.
    @test:selfhost_trio_completes_within_validation_budget
    @test:lean_kernel_caches_whole_program_indexes_outside_inner_loops
    @test:linked_lean_indexes_large_single_function_without_nested_copying
    @test:ci_keeps_formal_verifier_scaling_canary
46. **A shift by a `@SecretCT` amount is rejected (CT008).** A shift by a data-dependent count is
    variable-time on cores without a barrel shifter and on microcoded shift paths, so the count
    leaks through timing — the class the `@SecretCT` sublattice promises to reject. Until
    2026-09-30 nothing did: `a << n` with `n: i64 @SecretCT` compiled with an empty diagnostic set
    on main `ae026aec`, for `>>`, for `i32` and `u64`, and with both operands secret (the taint
    pass checked only `/`, the formal gate has no shift policy class). The CT008 arm beside CT007's
    in `taint_check.rs` rejects a `<<`/`>>` whose AMOUNT (right operand) carries `@SecretCT` with
    `T034`, on the label rather than the syntax, so a `let`-copied or arithmetic-derived amount and
    the compound `<<=`/`>>=` forms (the same `Binary` node) are rejected identically. The shifted
    VALUE is exempt at machine width (`i32`/`u32`/`i64`/`u64`) — a shift by a `@Public` count has a
    count-only latency and is how constant-time code masks and rotates a secret — and a plain
    `@Secret` amount is outside the discipline; both still compile. A `u256` `@SecretCT`
    value shifted by a `@Public` amount passes the taint pass but is then refused by the formal gate
    as `I013` on the `u256_shl`/`u256_shr` lowering (measured 2026-09-30 on `ae026aec` and on this
    branch), so the exemption is not a `u256` statement; a `u256` `@SecretCT` amount is `T034`.
    `T034` is oracle-only: the selfhost shadow has no shift rule and the SH-TAINT differential
    filters both sides to its compared core set. The dedicated fixture is a parity
    manifest row and a `registry_wired` requirement.
    @test:ct008_shl_by_secret_ct_amount_rejected
    @test:ct008_shr_by_secret_ct_amount_rejected
    @test:ct008_shift_by_secret_ct_amount_rejected_for_i32_and_u64
    @test:ct008_shift_with_both_operands_secret_ct_rejected
    @test:ct008_let_copied_secret_ct_amount_rejected
    @test:ct008_arithmetic_derived_secret_ct_amount_rejected
    @test:ct008_compound_shift_assign_by_secret_ct_amount_rejected
    @test:ct008_secret_ct_value_shifted_by_public_amount_accepted
    @test:ct008_public_shift_accepted
    @test:ct008_secret_non_ct_amount_is_not_a_ct_violation
    @test:ct008_anti_stub_planted_secret_ct_amount_in_the_accepted_shape_is_detected
    @test:t034_message_and_hint_name_the_amount_and_the_sound_alternative

47. **`verify-cert --wasm` binds the shipped module to a fresh compilation of the source, never to
    the certificate's own fingerprint field.** The certificate is unsigned JSON, so its
    `wasm_inner_fingerprint` is attacker-writable; a certificate honest for its source and rebound
    to a foreign module's bytes used to verify OK because re-derivation compared only source-derived
    fields. Re-derivation now diffs the fresh module's inner and outer fingerprints (typed R814 /
    R815), the shipped bytes must validate as a WebAssembly module before they are hashed, and a
    skipped re-derivation (compiler-version skew) fails the `--wasm` verdict closed (R821) instead
    of degrading to hash equality against the certificate. Each rejection is asserted as an exact
    code set on the pure verifier and on the binary's JSON envelope; the comparator ships an
    anti-stub that fires on a planted rebinding of each fingerprint. Source-only verification under
    version skew is unchanged, as is the `run`/`forge --cert` gate.
    @test:verify_cert_rejects_cert_rebound_to_foreign_wasm
    @test:verify_cert_refuses_junk_wasm_bytes
    @test:verify_cert_refuses_wasm_binding_under_version_skew
    @test:verify_cert_wasm_binding_verdicts_are_typed_and_fail_closed
    @test:diff_certificates_flags_rebound_wasm_fingerprints

### Effect checker scope

48. **The inner-ring effect-check exemption is pinned and fenced, for non-generic code.** The
    effect checker skips every inner-ring module — the default ring when no `#[ring]` attribute
    is written — so an undeclared-effect direct call, a closure DEFINED AND APPLIED inside one
    inner-ring function under an empty row, an `alloc` under an empty row, and a `handle Unsafe`
    all compile clean there, while
    byte-identical programs under `#[ring(outer)]` reject with exactly E001, E001, E001 and E002.
    The closure clause is scoped to that shape because that is the shape the pin measures; it is
    not a statement about effectful closures in general.
    For non-generic code the exemption is confined to the inner ring (a non-generic outer-ring fn
    placed after an inner-ring module still rejects with exactly E001). It is bounded by the host
    boundary, not by an absence of effects: `alloc` is an inner-ring primitive that performs the
    registered `Alloc` effect and is simply not charged to a row there, which is what the
    exempt-versus-E001 alloc pin measures. What inner-ring code cannot do is reach the host, and
    two fences carry that weight, each pinned as an exact code set: an inner-ring `extern` call is
    exactly R003, and a direct inner→outer call is exactly R004. E003 — `FFI`/`Unsafe` in an
    inner-ring free-fn row is exactly E003 — is pinned here too but is row hygiene, not a
    host-boundary fence: it does not reach a row-less `handle Unsafe`, and its validator walks
    free `FnDef` items only. This is a pin on the documented design decision and those codes, not
    a claim that inner-ring effect rows are checked, and it says nothing about generic code:
    on `main` at `ae026aec` monomorphized instances were filed under the program's first module
    regardless of their defining module and the check keyed on that filing, so an outer-ring
    generic escaped the check (and R001/R002) when the first module was inner-ring, and an
    inner-ring generic was checked (E001/E002) and escaped R003 when the first module was
    outer-ring; claim 50 governs generic code by its DEFINER now (`docs/specs/lexical-generics.md`,
    LG-4), claim 57 the resolution of generic calls and bodies (LG-1..LG-3, LG-5, LG-6),
    SND-RING-001 records the ring-code side, and SND-EFFECT-001 and
    `tests/attack/KNOWN_GAPS.md` record the closed gaps.
    The exemption fails open if
    an inner-ring primitive that performs a host effect is ever added without removing the skip.
    Finally, this exemption does not scope the CODE E001, only the effect checker: the type
    checker's generic call path raises E001 too, for row contravariance on a generic callee's
    `Fn`-typed formal, and it is ring-blind. An effectful closure passed to such a formal with a
    concrete `! { }` row is exactly E001 under the default ring, an explicit `#[ring(inner)]` and
    `#[ring(outer)]` alike, and still exactly E001 when every module is inner-ring — so it is
    neither the exemption nor the routing gap. It is narrower than "generic callees are
    effect-checked": a row-variable formal or a pure closure argument is clean, the non-generic
    twin is exactly T071 rather than E001, and a `handle` at the call site does not silence it.
    E002, having its single emitter in the effect checker, IS scoped by the exemption.
    @test:inner_ring_direct_call_is_exempt_outer_fires_e001
    @test:inner_ring_closure_apply_is_exempt_outer_fires_e001
    @test:inner_ring_alloc_is_exempt_outer_fires_e001
    @test:inner_ring_handle_unsafe_is_exempt_outer_fires_e002
    @test:explicit_ring_inner_matches_the_default_ring
    @test:outer_ring_nongeneric_fn_after_inner_module_still_fires_e001
    @test:inner_ring_extern_call_is_fenced_by_r003
    @test:inner_ring_privilege_row_is_fenced_by_e003
    @test:inner_to_outer_cross_ring_call_is_fenced_by_r004
    @test:generic_callee_concrete_row_fires_e001_in_every_ring
    @test:generic_callee_e001_is_not_the_monomorph_routing_path
    @test:generic_callee_pure_closure_argument_is_clean
    @test:generic_callee_row_variable_absorbs_the_effectful_argument
    @test:nongeneric_callee_effectful_closure_argument_is_t071_not_e001
    @test:handle_at_the_call_site_does_not_silence_the_generic_row_check

49. **Two-ring emission resolves every direct call and every closure table slot to the function
    the AIR names.** Each ring's wasm module numbers its functions by position in that ring,
    while the AIR names global `FuncId`s (the id a direct call carries and the slot a closure
    stores). The emitter, and only the emitter, bridges the two: direct calls go through a
    per-ring `FuncId -> index` map, and each module's `call_indirect` table spans the whole
    program's ids with the ring's functions placed at their own global slots, so an
    inner-first layout (the default-ring layout) emits the same call indices as the swapped
    layout and a same-signature neighbour — a plain function or a closure — is never invoked
    in place of the named one. A lowered call whose callee sits in the other ring is never
    emitted: R004 rejects one in source, a monomorphized generic instance is filed into the first
    module of its DEFINER's ring (`docs/specs/lexical-generics.md`, LG-5), so a same-ring generic
    call lowers to a same-ring call in either module order and compiles, emits and RUNS, and the
    AIR-level gate `ring_check::check_air_ring_placement` refuses with R007 whatever still
    crosses after lowering — a lowering-inserted call (an outer-ring f-string, #772) or hand-built
    AIR — shown silent on every two-ring fixture, the generic shape in both layouts included, and
    firing on a planted cross-ring call. The emitter's narrated ICE is that gate's backstop.
    (Until LG-5 the instance was filed under the first module and took ITS ring, so R004-clean
    source lowered to a cross-ring call that the gate refused in both layouts — SR-018's bound,
    lifted by #768.) The static checkers decode every emitted `call` and every element
    segment, and are shown rejecting the old call formula planted at the exact call site and the
    old compact table planted over the sections, both in modules the wasm validator accepts;
    the runtime witnesses cover the outer->outer, inner->inner, same-signature function,
    closure, same-signature closure, and actor-handler shapes.
    @test:inner_first_outer_calls_resolve_to_the_named_callee
    @test:outer_first_twin_resolves_and_outer_bytes_are_layout_independent
    @test:outer_first_inner_calls_resolve_and_inner_bytes_are_layout_independent
    @test:same_signature_neighbour_is_not_called
    @test:closure_table_slot_is_its_global_id_and_the_ring_table_places_it_there
    @test:same_signature_closure_neighbour_is_not_in_the_named_closures_slot
    @test:actor_handler_calls_resolve_with_an_outer_module_first
    @test:cross_ring_call_reaching_emission_is_an_ice
    @test:a_generic_is_emitted_into_its_definers_ring_in_both_layouts
    @test:the_generic_shape_compiles_without_panicking_in_both_layouts
    @test:a_generic_instance_runs_in_its_callers_ring_in_both_layouts
    @test:the_gate_is_silent_on_two_ring_programs_that_are_placed_correctly
    @test:the_gate_rejects_the_hand_built_cross_ring_air
    @test:anti_stub_old_formula_index_is_detected_although_it_validates
    @test:anti_stub_old_compact_table_is_detected_although_it_validates
    @test:inner_first_outer_call_returns_the_named_callees_value
    @test:inner_first_same_signature_neighbour_is_not_invoked
    @test:inner_first_outer_closure_calls_through_the_ring_table
    @test:inner_first_same_signature_closure_neighbour_is_not_invoked
    @test:outer_first_inner_call_returns_the_named_callees_value
    @test:outer_first_actor_handler_calls_the_named_inner_helper

50. **A monomorphized generic instance — and any closure lambda-lifted while its body is
    checked — is effect- and ring-checked under its DEFINING module's ring and trust, whatever
    module sorts first and whoever instantiates it** (`docs/specs/lexical-generics.md`, LG-4).
    Since LG-2/LG-3 (claim 57) an instance body resolves names in its definer's scope and nowhere
    else, so the definer is the one module whose code the body can run and the one whose
    privileges it holds: exempt from the effect walk iff the definer is inner-ring, holding
    `handle Unsafe` authority (E002) iff the definer is `#[trusted]`, under the outer-ring rules
    (R001/R002) iff the definer is outer-ring and R003 iff it is inner-ring — exactly its
    non-generic twin's checker verdict, each pinned beside that twin or a same-layout control
    (SC-P4). The instance is also emitted in its definer's ring (LG-5, claim 49), so a program the
    checkers accept is not refused at emission. History: on `main` at `ae026aec` the walks keyed on
    the FILING module (`modules[0]`), so an inner-ring first module exempted an outer-ring
    generic's instance (an empty-row instance reaching `NetIO`, or an FFI chain behind an empty
    `tool_main` row, compiled clean and was certified) and an outer-ring first module let an
    inner-ring generic call an extern past R003; keyed on the name prefix (the CALLING module), an
    untrusted module's `handle Unsafe`, bare or wrapped in a closure, passed E002 from a trusted
    caller; BUG-5b rounds 1-3 then recorded the definer plus every module whose scope the body
    resolved names in and took their fail-closed MEET, because a free-fn body was re-checked in its
    CALLER's scope and an impl-method body fell back to the checked module's `use` scope — which
    rejected a trusted generic's `handle Unsafe` from an untrusted caller (bare, in a closure, and
    in a generic method whose first instantiator was untrusted) and a trusted module's generic
    extern wrapper instantiated by an untrusted module, where every non-generic twin was accepted
    (SR-019); and the meet governed checking only, so a same-ring generic call behind a first module
    of the other ring was refused at emission with R007 (#768). With the body checked at home the
    meet is the definer and those over-rejections are gone, each pinned as an accept beside its
    twin; the trust-laundering repros that motivated the meet stay exactly E002, because the
    untrusted code was the definer's all along; and the R007 refusals are gone with the filing.
    Not claimed: the ring-blind second E001 emitter (`bind_and_check_effect_rows`) reads no module
    at all, so the definer neither enables nor suppresses it (pinned, with a pure-closure control
    that compiles end to end); NON-generic inner-ring code stays exempt from the effect walk by
    design — this claim is about WHICH module governs a generic's body, not about whether the
    inner-ring exemption and its R003/E003/R004 fences are sound.
    @test:inner_first_outer_generic_fn_is_effect_checked
    @test:inner_first_outer_generic_impl_method_is_effect_checked
    @test:inner_first_outer_ffi_chain_rejects_without_certificate
    @test:outer_first_inner_generic_extern_call_is_r003
    @test:nongeneric_twins_prove_the_detectors_fire
    @test:outer_generic_declaring_its_effect_is_accepted
    @test:use_imported_generic_is_checked_under_definer_trust
    @test:nongeneric_and_same_module_twins_prove_e002_fires
    @test:trusted_generic_handle_unsafe_is_accepted_from_an_untrusted_caller
    @test:trusted_generic_method_handle_unsafe_is_accepted_whoever_instantiates_it
    @test:caller_scope_helper_never_reaches_a_generic_body
    @test:impl_method_body_resolves_only_in_its_definers_scope
    @test:inner_ring_generic_exemption_follows_its_definer
    @test:inner_ring_generic_handle_unsafe_follows_its_definer
    @test:outer_generic_cannot_reach_an_inner_callers_extern
    @test:outer_ring_cap_rules_follow_the_definer_for_generics
    @test:closure_lifted_in_an_instance_is_checked_under_definer_trust
    @test:closure_trust_twins_prove_e002_fires_through_a_closure
    @test:trusted_generic_closure_is_accepted_from_an_untrusted_caller
    @test:review_repros_borrowing_a_trusted_modules_authority_are_e002
    @test:inner_ring_definer_accept_does_not_reach_the_ring_blind_row_check
    @test:trusted_generic_wrapper_is_accepted_from_an_untrusted_module
    @test:r008_call_half_holds_an_untrusted_definers_own_extern
    @test:r008_call_half_message_names_the_definer
    @test:ring_routing_mirror_direction_accepts_legal_generics

51. **A restricted capability cannot enter a slot through an alias.** Both authority checkers key
    a slot's contents on the taking function's own AIR variable (the Z3 meet over same-variable
    puts; the Lean at-ceiling cell for a parameter or state slot), so a `.restrict`ed cap put
    through a callee's `Slot<Cap>` parameter, an actor-state slot in another handler, or a
    `let s2 = s` copy was invisible to the take and reached a full-authority sink. The
    solver-independent slot escape gate (C013) rejects every possibly-restricted put into a slot
    that is not a confined `slot_new` local of the same function, on every build; the documented
    cross-handler pattern (a handler putting its own full payload parameter into a state slot)
    stays accepted. On the solver lane the prover alone is pinned as still accepting the aliased
    put — the fact that makes the gate load-bearing — while the pipeline rejects it (SR-020).
    The gate's predicate is WIDER than its motive and the exclusion is stated as such: a cap may
    be put into an aliasable slot only if its origin is one the gate recognises as full (a
    non-closure parameter, `mint`, an actor-state read or a DIRECT call result — a closure-call
    or FFI result is not), and the result of ANY `slot_take`, full or restricted, is not. So
    take-and-put-back, a refill cycle and moving a cap between two state slots are C013 with no
    `.restrict` anywhere in the program, while the same take-and-put-back through a confined
    local still compiles, and the C013 message states that predicate. The actor-state-read origin
    is not an assumption: claim 52 (C014) enforces that a cap-typed state field only ever holds a
    capability with a recognised full origin. These wider-residue pins are default-lane:
    `slot_alias_escape.rs` is compiled out under `solver`.
    @test:restricted_put_through_a_callee_slot_parameter_is_c013
    @test:restricted_put_into_an_actor_state_slot_is_c013
    @test:restricted_put_through_a_copied_local_slot_is_c013
    @test:take_and_put_back_through_an_actor_state_slot_is_c013_with_no_restrict
    @test:take_and_put_back_through_a_slot_parameter_is_c013_with_no_restrict
    @test:relaying_a_full_cap_out_of_a_local_slot_into_a_parameter_slot_is_c013
    @test:a_refill_cycle_through_an_actor_state_slot_is_c013_with_no_restrict
    @test:moving_a_cap_between_two_state_slots_is_c013_with_no_restrict
    @test:take_and_put_back_through_a_confined_local_slot_still_compiles
    @test:anti_stub_aliasing_the_confined_cycle_slot_is_what_makes_it_c013
    @test:c013_message_on_a_put_back_states_the_predicate_not_the_motive
    @test:anti_stub_a_planted_restrict_in_the_accepted_twin_is_detected
    @test:documented_cross_handler_state_slot_pattern_stays_accepted
    @test:slot_alias_through_callee_parameter_is_outside_the_meet_and_closed_by_c013

52. **A capability read from actor state is full, because nothing narrower can be stored there.**
    Every authority checker classifies a capability read from a cap-typed actor-state field as
    full authority: the slot escape gate's state-read origin (claim 51), the Z3 prover's full mask
    for a state-read cap variable, and the Lean verifier's cell binding. Until C014 that was an
    unenforced premise. The type checker makes a non-`mut` field writable only in `init` (T123)
    and forbids a `mut` cap field (C011) but never checked the AUTHORITY of the stored value, so
    `init(f: Fuel) { fuel = f.restrict(burn); }` compiled and a handler's `use_full(fuel.draw(n))`
    sank a restricted capability — with no slot involved, and through an actor-state slot with
    C013 silent. The solver-independent state-cap origin gate (C014, the same module as C013)
    rejects every `StateWrite` of a capability whose origin the C013 classifier does not accept —
    a bare `init` parameter, `mint`, a state read or a direct call result, through
    `let`/`draw`/`split` — in `init` and in every handler alike, on every build. Storing the bare
    parameter or a `draw` off it still compiles, as do the corpus actors that populate the field
    positionally through an empty `init`; the handler-narrowing form keeps its earlier type-check
    rejection, and the gate's own coverage of a handler store is pinned at the AIR level in
    `slot_escape`'s unit tests. These pins run on the default lane from a file with no lane
    `cfg`; its solver-lane run is CI's (SR-021).
    @test:init_restricting_its_parameter_into_a_state_cap_is_c014
    @test:init_restricting_through_a_let_into_a_state_cap_is_c014
    @test:a_state_cap_narrowed_in_init_cannot_reach_a_state_slot
    @test:init_storing_a_slot_take_result_into_a_state_cap_is_c014
    @test:a_handler_narrowing_a_state_cap_keeps_the_immutability_rejection
    @test:init_storing_the_bare_parameter_still_compiles
    @test:init_storing_a_draw_off_its_parameter_still_compiles
    @test:anti_stub_a_planted_restrict_in_the_bare_parameter_init_is_detected
    @test:c014_message_and_hint_name_the_store_and_the_sound_alternative
    @test:c013_rule_names_a_direct_call_result_and_rejects_a_closure_call_result
    @test:the_empty_init_positional_corpus_actors_stay_accepted

### Heap contents (taint)

53. **Heap contents are floored, not trusted: a raw load or typed memory read reaches a @Public
    sink only if no non-@Public write can have reached its bytes first.** Taint labels ride on
    values and on a pointer local's alloc-site region, never on heap contents, so before this rule
    a `load8` through an address the checker could not tie to a labeled region — a host-written
    digest at a predicted bump address, a stored @Secret read back through a fresh region's
    pointer — was read at the pointer's @Public label (BUG-2, verified end-to-end). `taint_check.rs`
    now carries two monotone per-function floors, raw-load and typed-read, joined into every raw
    load and every typed memory read. They are raised by FFI (S1); by every non-@Public memory
    write, keyed on the value's static type at one choke point (S2), including a store's address
    operands (S6); by raw stores that can land inside a live typed aggregate (S4) and by projected
    writes read back through an alias (S7); at a call site by what the callee can have written (S5)
    and read (S8), transitively over the call graph, with unnamed callees at the program-wide
    bound; by a closure body flowing back to its construct site (S9); by the least fixpoint of what
    every handler of an actor leaves in persistent state (S10); and by string literals and
    f-strings, which are reads of shared static data (S11). Which intrinsics read or write memory
    is one total classification with a planted-variant census; which EXPRESSIONS are typed reads is
    `reads_typed_memory`, and since M6 ADDRESS LABEL (claim 55) the memory-free intrinsics —
    `alloc`, `ct_eq`/`ct_select`/`ct_lt`, a width conversion, a trap — are not among them: they
    read nothing, and their operands already carry their floors. Every switch only ever raises a
    label (fail closed), is `pub const` and measurable off, and is on as shipped except S3 (the
    pinned configuration). The floors label what a READ returns; a pointer that reaches a sink
    UNREAD — `tool_main` returning its output buffer's packed pointer, the host reading the
    buffer — carries the M6 region taint instead, which every raw write raises for every region
    its ADDRESS may point into, at the value, address and bound joined with the pc. (Corrected,
    round 9: this sentence used to read "for every operand that is a regioned local — a local
    bound to `alloc`, or to `+`/`-` arithmetic over `alloc` calls and regioned locals; a write
    through any other pointer expression is attributed to no region", the SR-027 surface. Now
    every parameter and capture is regioned at entry; the regions of an expression are the union
    over every operand of every kind — `out | 0`, an array element or record field read, a
    pattern's bindings over its scrutinee, and a callee's result over its arguments plus a fresh
    buffer exactly when the callee can return a pointer; and a pointer the function cannot
    attribute — a raw read, a state field, an unnamed or unknown-returning callee's result, an
    extern call's cell, a bare constant — points into the pseudo-region UNKNOWN, whose taint
    every regioned pointer folds: address-blind, as the floors are.) The region taint is also
    what a callee's summary carries per parameter slot so the call site taints the argument it
    wrote through, with `writes_unregioned` for a write no region of the callee's frame could
    name; what a closure body flows back to its construct site;
    and whose region facts are joined at every control-flow merge — loop back-edges, `if` and
    `match` arms, the right operand of `&&` / `||` (an `if` arm since FG-2: it was analysed in a
    dropped copy of the environment, losing what a callee there wrote), block shadows — so a
    pointer rebound on one path is attributed to every candidate region at the store. Each closed channel is pinned exact-set on both sides — the
    leak as `T001`, a clean twin accepted — and the coarse rules' false positives are pinned as
    counted costs rather than hidden. What this does NOT cover is §C HF-1 and §D.
    @test:ffi_digest_read_through_predicted_address_is_t001
    @test:callee_storing_its_own_secret_through_a_returned_caller_pointer_is_t001
    @test:pointer_rebound_across_a_loop_back_edge_taints_the_returned_region_is_t001
    @test:alloc_plus_zero_bound_directly_then_stored_through_and_returned_is_t001
    @test:secret_stored_through_the_parameter_pointer_then_returned_is_t001
    @test:secret_stored_through_the_parameter_pointer_by_a_callee_then_returned_is_t001
    @test:pointer_smuggled_through_an_array_element_then_stored_through_is_t001
    @test:secret_stored_through_a_record_field_pointer_then_returned_is_t001
    @test:secret_stored_through_a_callees_pointer_result_then_the_buffer_returned_is_t001
    @test:secret_stored_through_the_pointer_or_zero_then_returned_is_t001
    @test:callee_storing_a_secret_at_a_constant_address_taints_the_callers_buffer_is_t001
    @test:secret_store_read_back_through_fresh_region_is_t001
    @test:secret_raw_store_into_typed_array_read_back_via_index_is_t001
    @test:public_value_stored_at_a_secret_address_is_t001
    @test:alias_taken_before_a_secret_element_write_is_t001
    @test:callee_typed_write_of_its_own_secret_through_mut_is_t001
    @test:short_circuit_callee_storing_a_secret_through_the_callers_buffer_is_t001
    @test:short_circuit_callee_writing_a_secret_through_a_mut_array_is_t001
    @test:short_circuit_callee_storing_under_a_secret_left_operand_is_t001
    @test:helper_returning_a_raw_read_after_callers_ffi_is_t001
    @test:str_from_raw_over_the_ffi_digest_is_t001
    @test:grant_closure_writing_its_own_secret_into_a_capture_is_t001
    @test:handler_reading_state_another_handler_wrote_at_a_secret_index_is_t001
    @test:named_callee_reading_a_string_literal_after_a_secret_store_into_it_is_t001
    @test:f_string_compare_after_a_secret_store_is_t001
    @test:intrinsic_memory_census_is_total
    @test:heap_floor_switch_configuration_is_pinned

### Self-hosted backend parity (SHP)

54. **On every program production accepts in the gated corpora, the committed self-compiled
    compiler, handed the program production compiled, emits production's module or refuses; the
    divergence set is pinned empty.** The seed and production `compile_module` both compile every
    program production accepts in three corpora: the parity-manifest roots plus the Z3 corpus, the
    agent tools, and the SIGIL programs embedded in the test sources (the self-hosted differential
    suites excluded, being curated to the self-hosted surface). Both compile one input: the seed is
    handed every file of production's source map in its order, so a program production expanded with
    ambient stdlib modules reaches the seed with those modules after the source (SHP-3). On every
    such program, production's stages (the stage chain the seed mirrors, plus the effect desugar)
    are shown compiling that text to production's exact modules, and a floor on those programs
    (`SHP_EXPANDED_FLOOR`) keeps the check from going vacuous. Each seed answer is classified
    Identical, Poison, Refused, Trap or Diverge, and the classifier fails closed: a refusal counts
    only in the exact form the pipeline writes (the poison marker alone, or a known stage and a
    well-formed code stream), and any other output is a divergence, as is a module count that
    differs from production's: a program with an outer-ring module is answered in the protocol's
    two-module form, inner then outer, and each module must be production's. The divergence count
    (`SHP_KNOWN_DIVERGENCES`) and its label set are pinned EMPTY, so any divergence fails the gate;
    traps and production panics are exact sets; and per-corpus floors on byte-identical programs
    (`SHP_IDENTICAL_FLOOR_F`, `SHP_IDENTICAL_FLOOR_T`, `SHP_IDENTICAL_FLOOR_X`) and on accepted
    programs (`SHP_CORPUS_FLOOR_F`, `SHP_CORPUS_FLOOR_T`, `SHP_CORPUS_FLOOR_X`) keep coverage from
    eroding and the gate from going vacuous. Programs of every construct class SHP-0b fixed or
    fenced (the classes its review found outside the corpora included), SHP-1 taught or fenced,
    SHP-2b emitted or fenced, SHP-5a's shadow admitted or its emitter fenced, SHP-5b emitted or
    fenced (security release, cap borrows and the capability operations) and SHP-5c-3 emitted or
    fenced (the slot intrinsics and region statements) are pinned by name to their verdicts, so a regression fails by the construct's name; the fence comparator is shown
    reporting a planted wrong pin. The production AIR statement kinds Identical programs carry are
    a grow-only set (`SHP_IDENTICAL_KINDS_COUNT` is its size), and its comparator is shown
    reporting a planted kind and a removed one, each by name. A call to an
    extern another module declares, which production rejects, is pinned refused by the seed too, and
    a module answer is shown not to pass; so is an extern named like any intrinsic production's
    resolver lists, read from that resolver. The classifier is shown catching a flipped byte, an
    empty module and an invalid one, and every malformed refusal form; every malformed two-module
    form (swapped, missing, empty or extra modules) and an outer module whose call names a
    same-signature neighbour by its global function index (SR-018's bug); the expansion check
    failing a text that drops one of production's modules and one that holds them in another order,
    and a handler program production expands compiling to production's modules only with the effect
    desugar; the extractor finding every planted literal form while comments, doc comments and char
    literals yield nothing; and an embedded program's label staying with its pin when a copy of the
    program appears in another file. The gate runs in the default `test` lane. **Scope, stated
    exactly:** this bounds the seed on these corpora and the named fences, nowhere else; and an
    Identical module is exactly as correct as production's, no more.
    @test:shp_divergence_is_exactly_the_pinned_set
    @test:shp0b_fences_hold_on_the_committed_seed
    @test:shp1_fences_hold_on_the_committed_seed
    @test:shp2_fences_hold_on_the_committed_seed
    @test:shp5_fences_hold_on_the_committed_seed
    @test:shp5_the_taint_stage_passes_control_flow_over_secrets
    @test:shp5b_fences_hold_on_the_committed_seed
    @test:shp5b_identical_kinds_cover_the_pinned_set
    @test:shp5c3_fences_hold_on_the_committed_seed
    @test:shp_classifier_detects_planted_divergence
    @test:shp2_classifier_reads_the_two_ring_form
    @test:shp3_the_seed_is_handed_the_program_production_compiled
    @test:shp3_production_stages_include_the_effect_desugar
    @test:shp2_call_to_another_modules_extern_is_refused
    @test:shp2_extern_named_like_an_intrinsic_is_refused
    @test:shp_extractor_finds_planted_programs
    @test:shp_labels_stay_with_their_pins

55. **`@SecretCT` labels a buffer: a pointer's bits are told apart from the contents its buffer
    holds, a typed array's label is its payload on both sides of the formal gate, a `@SecretCT`
    value survives a loop, and a `@SecretCT` array is indexed by a variable.** Until M6 ADDRESS
    LABEL (2026-10-29) none of the first three
    held, each measured on main before the change. The taint checker's `lookup` folds a pointer
    local's region taint into its label — what makes the returned-pointer sink see a stored secret
    (claim 53) — and CT006 and a `let`'s declared-label checks read that conflated label as the
    pointer's ADDRESS, so the second `store8` into a buffer holding a `@SecretCT` byte was `T025`,
    a public copy of the pointer (`let q: i64 @Public = out + 1`) was `T001`, and a fresh `alloc`
    after any secret store was a `@SecretCT` pointer because every intrinsic result took the
    typed-read floor. Now `address_label` reads the BITS — a scalar local's binding, an integer
    literal, the arithmetic and bitwise operators, `ct_select` — joined with the pc, for exactly
    CT006 and what a `let` or an assignment declares; every other consumer (a sink, a call
    argument, an operator) keeps the conflated label, so binding the bits launders nothing (a
    public copy still carries its buffer's contents to the sink), and the memory-free intrinsics
    (`alloc`, `ct_eq`/`ct_select`/`ct_lt`, a width conversion, a trap) are no longer typed reads. A
    pointer whose bits ARE `@SecretCT` — a secret-derived address, a `@SecretCT`-declared pointer,
    a pointer chosen by a `@SecretCT` selector, a `@SecretCT` pointer parameter dereferenced — is
    still `T025`, and the call boundary still reads the conflated label, so a raw buffer is labeled
    within a function and a buffer that crosses functions is a typed array. The formal projection
    selected the base of every dynamic element access for the T025 class, so the kernel read a
    `[i64; 4] @SecretCT` array's payload label as its address and refused `a[1]` as `I013`;
    `AirDynamicBase` now tells an aggregate base — an array or slice, payload label, an empty
    selection window as `LoadField`/`StoreField` always had, the T024 class selecting the index —
    from a raw `vec_load`/`vec_store` base, whose bits are the address and stay selected. A
    `@SecretCT` slice bound is CT005 (`T024`) at the taint pass, the rule the kernel's withdrawn
    selection used to stand in for; the kernel still refuses that shape on its own through the
    bounds checks' trap. A `@SecretCT` local reassigned in a loop, or produced by a width conversion
    or a borrow, was refused as a malformed record (`I013`): the kernel asks every scalar, aggregate
    or projection into a `@SecretCT`-contracted value for the CT-source class and the projection
    queued it for assignments only; now a phi and every such producer carry it, and a plain
    `@Secret` source merging in is the kernel's CT016 (`I013`; the taint pass checks CT016 at
    declarations, returns and arguments, not at an assignment — a worse message, not an accept).
    A `@SecretCT` array indexed by a VARIABLE was refused by the same kernel, and the first round
    pinned it open: the bounds check loaded the array's length THROUGH the array, the kernel
    labelled that load with the payload label, and the check's trap was a secret-dependent branch
    (`I013`). Since the second round (the same day) the check reads a `[T; N]`'s length as the
    constant `N` its type carries — what `lower_slice_expr` always emitted for a whole-array
    borrow; the array header still holds `N` for the for-in loop and `.len()`, so the layout is
    unchanged — and the trap is a public branch: the read, the write and the indexed loop over
    limbs (the constant-time shape that had to be unrolled) verify. A `@SecretCT` INDEX is still
    CT005 (`T024`) and a for-in OVER a `@SecretCT` array is still CT003 (`T022`), both at the
    taint pass. Output-changing: every parity row whose program indexes an array by an index the
    type check did not prove in bounds moved in its `wasm_inner` digest alone (the header
    `i32.load` is an `i32.const`), no verdict or diagnostic moved, and the self-hosted emitter
    mirrors the constant (claim 54; the seed succession is the newest row of
    `seed/PROVENANCE.md`). STILL OPEN, pinned exact: any index into a `@SecretCT` SLICE — its
    length is dynamic, read from the fat-pointer header at the payload label, so the check's trap
    stays a secret-dependent branch. The first round's rules are oracle-only: the shadow keeps the
    conflated label and has no slice-bound rule (`sh-security-checkers.md`). No corpus verdict
    changed in either round.
    @test:second_store_through_a_buffer_holding_a_secret_ct_byte_is_clean
    @test:public_copy_of_a_pointer_after_a_secret_ct_store_is_clean_and_stored_through
    @test:pointer_rebound_after_a_secret_ct_store_is_clean_and_stored_through
    @test:secret_ct_byte_read_back_through_its_buffer_is_secret_ct_and_clean
    @test:limbs_stored_through_loop_rebound_pointers_are_clean
    @test:vec_store_twice_into_a_buffer_holding_a_secret_ct_element_is_clean
    @test:pointer_selected_by_a_public_condition_over_secret_ct_buffers_is_clean
    @test:fresh_alloc_after_a_secret_ct_store_is_a_usable_address
    @test:ct_eq_over_public_values_after_a_secret_ct_store_stays_public
    @test:secret_ct_derived_address_is_t025
    @test:pointer_declared_secret_ct_cannot_be_dereferenced_is_t025
    @test:pointer_selected_by_a_secret_ct_condition_is_t025
    @test:vec_load_at_a_secret_ct_derived_base_is_t025
    @test:secret_ct_pointer_parameter_dereferenced_is_t025
    @test:secret_ct_buffer_handed_to_a_public_pointer_parameter_is_the_call_boundary_is_t001
    @test:public_copy_of_a_secret_buffers_pointer_still_carries_its_contents_to_the_sink_is_t001
    @test:public_byte_at_a_secret_derived_address_still_floors_the_read_back_is_t001
    @test:typed_length_read_after_a_secret_ct_raw_store_is_still_floored_is_t001
    @test:let_binding_of_an_alloc_after_a_secret_raw_store_stays_clean
    @test:ct005_slice_with_secret_ct_start_rejected
    @test:ct005_slice_with_secret_ct_end_rejected
    @test:ct005_slice_with_public_bounds_accepted
    @test:ct006_load_from_secret_ct_pointer_rejected_without_formal_preemption
    @test:v9_reads_and_writes_a_secret_ct_array_at_proven_indices
    @test:v9_accepts_a_secret_ct_local_carried_around_a_loop
    @test:v9_accepts_a_secret_ct_width_conversion
    @test:secret_source_assigned_into_a_secret_ct_loop_local_is_refused_by_the_kernel
    @test:v9_reads_and_writes_a_secret_ct_array_at_a_variable_index
    @test:secret_ct_array_indexed_by_a_secret_ct_variable_is_t024
    @test:for_in_over_a_secret_ct_array_is_t022_at_the_taint_pass
    @test:secret_ct_slice_indexed_is_refused_by_the_kernels_bounds_trap_is_open
56. **A tool's entry takes its two inputs and host-granted capabilities, and nothing else, and
    declares its result `@Public`.** The entry is the one function named `tool_main`, and the
    compiler and the runtime find it by one rule (`sigil_abi::select_tool_entry`: the export named `<module>__tool_main`); a module in which
    no export, or more than one, is so named is `S002` from `compile_tool` and is refused by the
    runtime. A `tool_main` the forge cannot call — fewer than two parameters, an input that is not
    an integer, a return that is not an `i64`, a parameter after the inputs that is not a
    capability — is `S002` from `compile_tool`, so from every executor, and from a single-file
    `sigil check`, which lists the capability types the entry takes under `entry_caps`. Each capability parameter
    is a grant the host makes, by type name: `sigil forge --grant-cap <Type>`, one flag per type
    the entry takes, gated in both directions on every run whether or not a certificate is
    supplied (`R822` names the types the entry takes that no flag grants and the flags for types it
    does not take), and the runtime refuses on its own an entry whose parameters past the inputs
    the types the host states for it (`entry_caps`) do not number, or whose types `IoGrants::caps`
    does not name in both directions — so `execute_ephemeral`, which is told no type, and the
    library executors, which grant none, refuse every entry that takes a capability. A granted
    parameter receives an inert handle; the forge has no capability table, and the grant is the
    host's agreement to what the capability authorizes, a declassification above all. And the
    entry's result is declared `@Public`: one declared above it, or `@Flow`, is `S002` from
    `compile_tool` and from a single-file `sigil check` or `sigil run`, and `R800` from
    `sigil run --package` (the same predicate), because a host hands the result to its caller
    with no label policy of its own; a tool holding a secret releases it with `declassify` and a
    granted capability. The rule is about the declared result: what reaches it is the taint
    checker's claim, with its accepted residuals (SR-025, SR-026). `sigil-mcp`'s `sigil_check`
    applies the same rules, through `tool_entry_capabilities` (`S002`); `sigil check --package`
    applies none of them yet, and passes an entry every host refuses (OPEN in
    `tests/attack/KNOWN_GAPS.md`). Until
    2026-10-29 the entry was chosen by name alone and the runtime filled every parameter past the
    first with the input length, so a tool declaring `DeclassifyCT` and `Declassify` parameters
    released a `@SecretCT` input byte as `@Public` output under no grant at all; until 2026-11-10
    the compiler described the first function whose export name contained `tool_main` while the
    runtime called the real entry and only counted the grants, so a decoy declared before the
    entry chose the type the host granted (HB-01; both in `tests/attack/KNOWN_GAPS.md`).
    @test:tool_entry_lists_its_capability_parameters_in_order
    @test:tool_entry_without_capability_parameters_lists_none
    @test:tool_entry_the_forge_cannot_call_is_s002
    @test:tool_entry_is_the_function_named_tool_main_not_a_decoy_beside_it
    @test:tool_entry_absent_or_ambiguous_is_s002
    @test:every_wasm_function_export_is_an_air_export_name
    @test:only_a_module_function_named_tool_main_is_an_entry_export
    @test:select_tool_entry_takes_the_one_entry_and_refuses_none_or_several
    @test:gate_forge_caps_matched_types_succeed_whatever_the_counts
    @test:gate_forge_caps_ungranted_type_is_missing
    @test:gate_forge_caps_flag_for_a_type_the_entry_lacks_is_extra
    @test:entry_caps_are_matched_by_type_name_in_both_directions
    @test:a_type_taken_twice_needs_one_grant
    @test:entry_capability_parameters_need_grants_and_receive_inert_handles
    @test:entry_with_one_parameter_is_refused
    @test:the_entry_is_the_export_named_like_tool_main_never_one_containing_it
    @test:an_absent_or_ambiguous_entry_is_refused
    @test:a_grant_count_matching_the_capability_parameters_is_not_a_grant
    @test:a_capability_parameter_is_granted_by_its_type_name
    @test:forge_refuses_an_entry_capability_nobody_granted
    @test:forge_runs_an_entry_whose_capabilities_the_host_granted
    @test:forge_refuses_a_grant_the_entry_does_not_take
    @test:forge_gates_the_capability_types_of_the_entry_not_of_a_decoy
    @test:check_json_reports_the_entry_capabilities
    @test:check_refuses_a_tool_main_the_forge_cannot_call
    @test:a_tool_entry_declared_above_public_is_s002
    @test:forge_refuses_an_entry_declared_above_public
    @test:package_run_refuses_a_root_entry_declared_above_public

57. **A generic free function is resolved, and its body is checked, exactly as a non-generic
    function is** (`docs/specs/lexical-generics.md`, LG-1..LG-3, LG-5, LG-6). LG-1: a generic
    callee resolves through the one call resolver — the caller's own module (either kind wins over
    an import), its `use` imports (`pub` items of both kinds; two candidate modules are N008), a
    qualified path (T155 for a private item, R004 across rings) — so a bare call to another
    module's generic without `use` is T062 like its twin (with the defining module named), a
    `use`'d generic in the other ring is R004, a qualified turbofish is honoured, a qualified
    variant constructor with a turbofish gets its bare spelling's verdict (both accepted where
    the turbofish agrees with the payload and the annotation; the turbofish itself is not read,
    the entry "A variant call's turbofish is never read" in `tests/attack/KNOWN_GAPS.md`), and
    the call-site region sink, `@ReadOnly` (T253) and
    exclusivity (T255) gates hold a generic callee as they hold a non-generic one; every verdict is
    pinned beside the non-generic twin, and the corpus fixtures
    `tests/reject/generic_bare_call_needs_use.sigil`,
    `tests/reject/generic_private_qualified_call.sigil` and
    `tests/reject/generic_body_cannot_reach_instantiator_private.sigil` carry them. LG-2/LG-3: an
    instance body — free fn, impl method or associated fn — is checked under its DEFINER's
    function sigs, actor sigs, `use` scope, ring and its own declared row, so it cannot name its
    instantiator's private functions (T062 bare, T155 qualified, in both module orders), it reaches
    another module's generic only through its own `use`, a nested instantiation checks each body at
    home, and a definer with no registered scope is an I001 — never the caller's scope. LG-5: a
    free-fn instance is named `{definer}::{mangled}` and shared by every caller at one type (two
    callers used to produce two instances with one export name, an I013 at certification), a
    closure lifted inside it is named after and filed into the definer, and every instance is
    filed into the first module of its definer's ring, so a same-ring generic call in a two-ring
    program compiles, emits and runs in either module order. LG-6: in a single-ring program that
    module is `modules[0]`, so the MONO-0 census, the certified byte pins (`pipeline_differential.rs`)
    and the seed held without regeneration. Not claimed: two `pub` generics of one bare name in
    different modules, each instantiated at one type, share an export name and fail closed as I013
    at certification (pinned as it stands; definer-qualified export names are the follow-up); the
    self-hosted compiler has no module-scope model and files every instance into the first module
    (§D).
    @test:lg1_bare_generic_call_needs_use_like_its_twin
    @test:lg1_private_generic_qualified_is_t155_like_its_twin
    @test:lg1_cross_ring_generic_call_is_r004_like_its_twin
    @test:lg1_ambiguous_import_is_n008_across_kinds
    @test:lg1_local_item_wins_over_an_import_of_either_kind
    @test:lg1_qualified_turbofish_is_honoured
    @test:lg1_variant_turbofish_qualified_matches_bare
    @test:lg1_call_site_gates_hold_a_generic_callee
    @test:lg2_generic_body_cannot_reach_its_instantiators_private_fns
    @test:lg2_generic_body_resolves_its_definers_imports_not_the_callers
    @test:lg2_nested_instantiation_resolves_in_each_definers_scope
    @test:lg3_impl_method_body_resolves_only_in_its_definers_scope
    @test:lg5_two_callers_share_one_definer_named_instance
    @test:lg5_instance_is_filed_into_the_first_module_of_its_definers_ring
    @test:lg5_two_pub_definers_with_one_mangle_fail_closed
    @test:lg5_closure_lifted_in_a_cross_module_instance_is_filed_with_its_definer
    @test:lg6_single_ring_instances_keep_their_first_module_filing
    @test:generic_free_fn_call_obeys_use_and_r004
    @test:generic_body_resolves_in_its_definers_scope
    @test:generic_body_cannot_reach_an_instantiators_extern
    @test:generic_qualified_extern_call_is_refused_by_privacy
    @test:r004_in_a_generic_body_follows_the_definer
    @test:a_generic_is_emitted_into_its_definers_ring_in_both_layouts
    @test:the_generic_shape_compiles_without_panicking_in_both_layouts
    @test:a_generic_instance_runs_in_its_callers_ring_in_both_layouts
    @test:mono0_census_pins

---

## §C — The honest bounds (anti-claims)

**These are load-bearing. Every downstream claim — papers, README, PR prose — must stay inside
them.** They are stated as anti-claims so a future reader cannot quietly widen them.

* **HB-1 — seed lineage is AGREEMENT, not provenance.** One residue is retired and one is not.
  RETIRED: the emit-lane bound, by claims 36–37 — `tool_main` drives the full seven-gate chain,
  and every gate is witnessed firing in the executed body. NOT retired, only made explicit and
  CI-enforced: the artifact is **oracle-built**. Claim 38 does not remove that dependence, it pins
  it — the committed seed is re-asserted byte-equal to a fresh oracle emit on every run, and the
  only `seed/PROVENANCE.md` row is genesis, oracle-built. CI **checks** that the seed reproduces
  itself; it never re-derives or writes one (the writer is the ignored succession ritual). So
  nothing in the bytes can distinguish seed-built from oracle-built while the two agree —
  agreement is what DDC offers, and it is detection, not provenance (HB-3 governs that claim).
* **HB-2 — SIGIL checks SIGIL over a curated fragment, with Rust still the trust anchor.** The
  first clause of the original bound — *no checker runs in the executed Stage-1* — is retired by
  claim 34: the checked capstone's executed path is `lex → parse → mn_expand → the seven gates →
  emit` over the certified artifact. Three clauses SURVIVE, unweakened: the fragment is
  **monomorphic** (mn_expand'd, house-dialect); each gate enforces only its **parity-covered code
  subset** — the tc gate is an ALLOWLIST of 25 T-codes, so every other T-code the oracle can emit
  is dropped there; T046/T071 are merely the two singled out in the source comment because the
  certified artifact would otherwise trip them, while T060/T062 are ENFORCED (a genuinely
  undefined callee rejects at the tc gate, claim 35, with the emit's `!!` poison as the last-line
  backstop for shapes still outside the covered projection); and Rust remains **both bootstrap
  and oracle**. "SIGIL checks SIGIL" is now true exactly as far as the shadows' differential
  evidence reaches, and no further.
* **HB-3 — a second implementation now closes the binary-vs-source gap; what survives is the
  SPEC gap and the toolchain regress.** The history: the original bound was *circularity* (the
  "independent" second compiler was the Rust oracle); claim 39 narrowed it to *time* (the frozen
  seed judges, but is itself oracle-built); and claim 40 retires that too. `interp/` is a SIGIL
  interpreter in Python — no Rust, no build step, no third-party packages, nothing ported from
  `crates/sigil-compiler/` — and it executes the certified source and reproduces
  `seed/sigil-seed.wasm` byte-for-byte. A Thompson backdoor in the seed's **binary** would make
  those differ, so that class is now detectable by an implementation the oracle did not produce.

  Three things survive, and they are not small:

  1. **A shared misunderstanding of the language is invisible.** Both implementations were written
     against the same understanding of SIGIL; if that understanding is wrong in the same way
     twice, they agree and are both wrong. DDC never addressed this class — the layered
     differential (claim 41) is the evidence that bears on it, and it is differential evidence
     over chosen inputs, not a proof.
  2. **`Vec` is substituted, not executed, and the driver is bypassed.** The interpreter provides
     `Vec` natively, so `stdlib/sigil/vec.sigil` is not run by the second implementation. The word
     "substituted" understates the reach: measured over a self-compile prefix, the `Vec` shim
     intercepts **269,370** method dispatches against **34,825** record- and enum-method calls that
     do execute as SIGIL — roughly eight times every executed SIGIL method call combined. It also
     calls `lex`/`parser_parse`/`mn_expand`/`sh_compile` directly rather than through the certified
     artifact's own `tool_main`, so that driver and the ingestion methods it uses
     (`from_bytes`/`unwrap_or`/`as_output`) are not executed either. Nor are `str::len`,
     `str::byte_at` and `str::substr`, which the interpreter implements natively — they genuinely
     ARE compiler primitives (`str_concat` calls `.len()` and `.byte_at()`, so treating them as
     library functions would be circular), but "everything else executes as real SIGIL" read past
     them. `vec_load`/`vec_store` are NOT in the surface either, in the opposite direction: they
     appear nowhere in `interp/`, because the substituted `Vec` sits above them and they never
     execute. Everything else — including the stdlib string layer (`str_concat`, `str_join`,
     `str_itoa`, `str_bytes_eq`) over a modelled linear memory with
     `alloc`/`store8`/`load8`/`str_from_raw` — does execute as real SIGIL. That
     string layer was substituted until an audit on 2026-08-02 found it: those four are not
     primitives, they are ordinary SIGIL called hundreds of times including from the emitter, and
     faking them made the comparison blind over exactly the region it was meant to cover.
  3. **The regress does not terminate.** Naming the actual stack: the evidence-producing lane runs
     **rustc + PyPy 3.10** (CPython locally), and PyPy's own bootstrap passes through CPython — so
     "two independently-derived toolchains" is generous, since the second is not independent of
     the third. What changed is still the size of the required conspiracy: an attack must now
     compromise several toolchains in mutually consistent ways rather than one compiler binary.

  Also unchanged: the demonstrated backdoor remains a **benign passive marker** with **no
  second-generation self-perpetuation** (a self-perpetuating quine is an explicit anti-goal), and
  the *genesis* seed was oracle-built (`seed/PROVENANCE.md` records it). What would strengthen
  this further is not another implementation but **independent authorship** — a second party
  writing an implementation from the specification without reading ours, or reproducing the seed
  from source on their own machines.

Four further scope limits, equally load-bearing:

* **The byte capstones are RELATIONAL.** Their headline assertion is Stage-1 == Stage-2, which
  stays green when both stages move together. Absolute size is carried by the §A pins, which now
  measure **both** sides — the oracle's output and Stage-1's own (claim 31). What remains
  relational is the *identity*, not the *size*.
* **The certified surface excludes a strip list** of stdlib leaf functions and (for the two library
  capstones) the driver.
* **The SIGIL checker is partial.** Refinement types absent; capabilities reduced to a bitwise
  shadow valid only on slot-free, full-mask-sink programs; ring, effect, taint and ownership all
  restricted to named code subsets. Post-AIR memory/fuel lowering is absent.
* **HF-1 — the heap floors (claim 53) are address-blind, Rust-only, and leave two channels
  OPEN, and one shape of a third.** Address-blind: no floor knows WHICH cell a raw store hit,
  so a callee that reads its own fresh aggregate after the caller's secret raw store is rejected
  — a counted cost, pinned — and
  nothing narrower than "any non-@Public write anywhere in the function" is sound without bounds
  proofs the checker does not have. Coarse on intrinsics until M6 ADDRESS LABEL (claim 55): every
  intrinsic result was treated as a typed read, so `let b: i64 = alloc(1)` after a secret raw store
  was rejected although `alloc` reads nothing — a counted cost then, pinned; the memory-free
  intrinsics are out of the typed-read set now, the pin is a clean twin, and a real typed read
  (`arr.len()`) keeps the floor. Coarse on the returned-pointer sink too: the
  label a callee's write puts on the pointer it wrote through is the callee's annotation bound,
  so a callee that MENTIONS a secret and stores a @Public byte through the caller's pointer
  taints it — a counted cost, pinned. Coarse across loop iterations: the loop fixpoint mints a
  body `alloc`'s region at the same id on every pass (all iterations' buffers from one site
  share a region — what keeps the state finite), so a pointer allocated in a loop body and sunk
  before that iteration's store reads the taint an earlier iteration stored through the same
  site — a counted cost, pinned. Address-blind on the returned-pointer sink too, since round 9:
  a raw write at an address no region can name — a bare constant, a pointer reloaded from
  memory, an unknown-returning callee's result — taints the pseudo-region UNKNOWN, which every
  regioned pointer folds, so `store8(2048, s)` beside an unrelated `out` taints `out`, and an
  integer parameter (regioned at entry like every parameter, as far as the body can tell) read
  after such a store folds the same label — two counted costs, pinned. Rust-only: S1–S11 are
  rules over the typed AST with no Lean counterpart; the CSIR occurrence model has no memory
  cell (§D). OPEN, each pinned as an exact ACCEPT so it cannot drift silently: the
  sink-INSIDE-callee form of the interprocedural load direction — a helper or closure that
  raw-loads (or reads a captured aggregate) after its caller's FFI or secret store and sinks the
  value inside its own body, the caller discarding the result; S3 `HEAP_FLOOR_PROGRAM_ENTRY`
  closes it at a measured corpus cost and is kept off — the allocation-size channel, where
  `alloc((s & 1) + 1)` moves the bump pointer and a later `alloc` difference reads the bit back
  with no write carrying the secret — and, of the UNREGIONED-POINTER channel through the
  returned-pointer sink, the one shape round 9 left: a sink pointer that is a bare CONSTANT no
  local ever holds (`store8(2048, s & 1); return 2048 << 32 | 1`), which has no region to fold.
  Until round 9 that channel was the whole surface: the M6 region model regioned only locals
  bound to `alloc`, or to `+`/`-` arithmetic over `alloc` calls and regioned locals, so a raw
  write through any other pointer expression — a parameter, including `tool_main`'s own
  `input_ptr` (the host's buffer: `store8(input_ptr, s & 1); return input_ptr << 32 | 1`); a
  callee's result; arithmetic other than `+`/`-`; a pointer read out of an aggregate (`let a =
  [out]; store8(a[0], s)`, a record field) — was attributed to no region and the returned
  buffer carried the secret unlabeled. Now every parameter and capture is regioned at entry,
  `regions_of` is total over the expression kinds (a callee's result over its arguments plus a
  fresh buffer exactly when the callee can return a pointer), a pointer the function cannot
  attribute points into UNKNOWN, and a callee carries `writes_unregioned` to its call sites;
  each of those shapes is pinned exact `T001` with a clean twin. A host-sink floor would close
  the constant shape — a design decision not made here. The floors are untouched by all three
  (they label reads; nothing here is read). The region also bounds neither the packed LENGTH the
  host reads — an over-long length on a clean neighbouring buffer exposes the tainted region
  beside it, which is also how an `alloc` never bound to a local is reached — nor a `+`/`-`
  offset that leaves its buffer, so the returned-pointer sink is open on those two shapes as
  well (disclosed, not pinned: a bounds model, not a region model, would close them). None is
  claimed closed anywhere: the open ones are registered as SR-025 (sink-inside callee), SR-026
  (allocation size) and SR-039 (the constant sink), tracked as #764; SR-027 (the unregioned
  pointer) is closed. A sink violation inside an assignment place's index is rejected as I013
  rather than T001: a worse message, not an accept.
  @test:named_callee_reading_its_own_fresh_array_after_callers_secret_store_is_a_counted_false_positive
  @test:let_binding_of_an_alloc_after_a_secret_raw_store_stays_clean
  @test:typed_length_read_after_a_secret_ct_raw_store_is_still_floored_is_t001
  @test:callee_mentioning_a_secret_but_storing_public_through_the_returned_pointer_is_a_counted_false_positive
  @test:pointer_allocated_inside_a_loop_body_sunk_before_the_iterations_store_is_a_counted_false_positive
  @test:helper_sinking_a_raw_read_inside_itself_after_callers_ffi_is_the_interprocedural_boundary
  @test:closure_sinking_an_aggregate_read_inside_itself_after_a_secret_write_is_open
  @test:secret_allocation_size_observed_through_the_bump_pointer_is_open
  @test:secret_stored_at_a_constant_address_beside_an_unrelated_buffer_is_a_counted_false_positive
  @test:integer_parameter_read_after_an_unattributed_secret_store_is_a_counted_false_positive
  @test:secret_stored_at_a_constant_address_then_the_constant_returned_is_open
  @test:secret_in_an_assignment_place_index_is_an_integrity_error_not_a_taint_one

---

## §D — Claims with NO executable proof

This deduplicated census accounts for 55 audit findings: **45 fixed**, **5 duplicate reports**,
**1 stale-note correction**, and **4 open** below, plus **1 disclosed at the BUG-2 heap-floor
landing**, **1 disclosed at the lexical-generics landing** and **1 disclosed at the FG-1 landing**
(7 unproven rows in all). Treat 7 as a floor, not a claim that no further gaps exist.

### Self-hosting and the capstones

@unproven **The 422 → 0 poison-census ratchet history is documentation only.** The narrative spine
of the self-hosting effort lives in a doc comment; only the terminal zero is asserted.

@unproven **The self-hosted compiler does not mirror lexical generics beyond the single-ring
corpora.** Production resolves a generic call through the caller's module scope and files its
instance into the first module of the DEFINER's ring (`docs/specs/lexical-generics.md`, claim 57);
the seed's signature table is program-wide and keyed by bare name, it has no `use`/`pub` gate, and
`mn_expand` appends every instance to the first module. Two shapes production now compiles are
therefore outside what the seed can mirror until the next seed succession: a same-ring generic call
behind a first module of the OTHER ring, which the seed places in module 0 and whose cross-ring call
it poisons (SHP-0 Poison, never Diverge); and two modules each defining a PRIVATE generic of one
name and instantiating it at one type, which production compiles with two bodies and the seed
dedups to one — a Diverge if it ever entered a corpus, so no test literal may add it (`lexical_generics.rs`).
Programs production newly rejects (a bare cross-module generic call, a body naming its
instantiator's private function) simply leave the SHP-0 accepted set. The single-ring fences and
floors held unchanged (`shp2_fences_hold_on_the_committed_seed`, claim 54).

### Pins and anti-erosion

@unproven **The branch-protection configuration cannot be asserted from a test.** `solver` is now a
required check, so Z3 claims are enforced per-PR — but that requirement lives on GitHub. A test can
pin the check NAMES (claim 15); nothing in-repo can prove protection is still enabled.

### Lean and the proofs

@unproven **Self-declared unproven, accurately** — M6b scoped/resume-once effect handlers,
AIR/Wasm adequacy for the abstract relational machine, and end-to-end hardware constant time.

@unproven **The production theorem begins at CSIR.** Rust source-to-CSIR projection, Lean native
code generation/runtime, Wasm emission, Wasmtime, scheduling, and hardware correspondence remain
trusted assumptions (SR-017); this specifically includes the Rust projector's security-only SSA
versioning, phi placement, and type-proved unreachable-edge facts. The linked verifier does not
prove those layers.

@unproven **The CSIR's semantic AIR model has no early-return edge for `?`.** `x?` lowers to one
AIR statement (`AirStmt::OptionTry`/`ResultTry`) whose emitted code returns `x` from the function
when it is `None`/`Err`, and `formal.rs` projects that statement as one `Project`, so the semantic
model the kernel checks at returns, and any property it checks at function exit, never sees the
exit. The taint pass carries the exit (its return sink and continuation, FG-1, 2026-11-10: the
`try_*` twins in `taint_join_early_exit.rs`; past a loop's exit and into its next iteration
since W8: the `a_function_exit_inside_a_loop_*` twins there), and the typed-AST taint graph the
kernel also checks projects `?` as the `match` it abbreviates, a dispatch CT use and a return
sink (`try_early_return_is_a_kernel_return_sink_like_its_match`); only the AIR model is
unfaithful.
Closing it needs the AIR lowering to give `?` a branch and a return block, or a change to what
APC-1 and `ProjectionKernel.lean` check. Owner: the project owner, with the AIR lowering's lane;
review point: the next change to how `air.rs` lowers `?`, or the next CSIR model version.

### Heap contents (taint)

@unproven **The heap floors are Rust-only.** S1–S11 (claim 53) are rules over the typed AST in
`taint_check.rs`. The Lean CSIR occurrence gate (`V9OccurrenceDataflow.lean`, `hostSeed`) has no
memory cell, so it models neither a raw store nor a shared-static-data read, and the λ-SIGIL taint
calculus is first-order over values; no Lean artifact says anything about heap contents. Their
evidence is the exact-set pin suite and the per-arm mutation runs recorded at landing — executable,
not mechanized (SR-022).

## §D2 — Known documentation drift (not claims; defects awaiting a fix)

<!-- Keep this section honest: if prose contradicts measurement today, it belongs here. -->


Distinct from the above: these are places where prose contradicts measurement TODAY. They are
listed for honesty and tracked as work, not counted as unproven claims.

**None open.** The single row here — retired capstone figures surviving in historical specs —
was re-measured on 2026-08-01 and found CLOSED: no capstone-scale byte figure exists anywhere in
`docs/**` or `README.md` outside §A's pins block above. (The drift ledger had itself drifted: the
row survived its own fix. That is the failure mode this file exists to catch, so it is recorded
rather than quietly deleted.)

## §E — Known holes in the emit surface

Superseding the prose table previously kept in an unmerged planning document. **Verdicts here are
measured by the fence registry, not asserted by prose** — that table's headline ("every item is
fail-closed, never wrong bytes") was **false as written** when first executed.

**Read this table as being about the SELF-HOSTED EMITTER, not about the language.** A **Poison**
row means the SIGIL-written emitter shadow refuses that construct and says so loudly. It does
**not** mean the construct is unsupported: every one of them parses, type-checks, lowers and runs
correctly under the production Rust compiler, and several are exercised by name elsewhere in this
file. The rows bound how far the self-hosted *projection* reaches — which is exactly the scope
§B claims for it.

| construct | measured verdict |
|---|---|
| 2+-binder match arm | **Poison** (fail-closed) |
| guarded match arm | **Poison** |
| wildcard-payload arm | **Poison** |
| string-literal pattern | **Poison** |
| range pattern | **Poison** *(was OracleRejects; fixture was malformed)* |
| closure capture | **Poison** *(was OracleRejects; fixture was malformed)* |
| recursive generic enum | **ByteEqual** *(was Diverge; fixed)* |
| u256 enum payload | **Poison** *(was ByteEqual; SHP-0b refuses every program that names `u256`, because the self-hosted emitter lowers `u256` values as scalars — claim 54)* |
| `?`, `Option::map` | **OracleRejects** — the fixture never reached the
  selfhost, so these rows are **unverified coverage**, not verified fences |

The exact unverified labels are pinned so one unverified row cannot silently replace another.

The range-pattern and closure rows moved on 2026-08-02, and how they moved is the point. Neither
was a fence and neither was a hole: both fixtures were simply written in the wrong language. The
range fixture used an exclusive `1..5`, which is not SIGIL grammar for a pattern (`..=` is), and
the closure fixture used Rust's `|x| …` spelling instead of SIGIL's `fn(..) -> T { .. }`. The
oracle rejected both on syntax, so neither row ever reached the shadow and neither measured
anything — while *reading* like evidence of an unsupported feature. Rewritten in SIGIL's own
grammar they reach the shadow and both measure Poison. A fixture that the oracle rejects is not a
finding about the implementation; it is a finding about the fixture.

---

*Authority: the Rust constants and the tests named above. If you are reading a number anywhere else
in this repository, assume it is stale until this file agrees with it.*
