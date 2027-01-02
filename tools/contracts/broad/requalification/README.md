# Stage E requalification

The working goal is to close the four recorded gaps, validate every original
outcome and earn four fresh independent passes on a frozen public interface.
Keep existing security checks, limits and execution authority unchanged.
M8 remains paused. This exercise neither opens later packets nor changes the
1,235-item language inventory.

## Outcome

**Four of four fresh challenges passed locally.** Together with E1 and E3
the current round covers 6/6 tasks, 4/4 multi-module cases and 4/4 pairs of
distinct implementations against shared specifications. E1 and E3 use
common operational references. R2 and R4 compare one observable result
while verifying the two different operational descriptions separately.
The original first-attempt score remains 2/6. The two rounds cover ten
distinct challenges, with four original misses retained as regressions.
Later stages, production admission and general source-level correctness
are outside this result.

| Fresh challenge | Compiled implementations and conclusion | Combined proof bytes |
| --- | --- | ---: |
| [R2](R2/README.md) | Eight stable selection passes and histogram with prefix scatter implement one centre-out sequence. Frame, returned window and every debit are checked. | 94,218 / 154,940 |
| [R4](R4/README.md) | Two binary searches and a tail-recursive midpoint count return the exact equality sum on 0–4,096 sorted bytes with a separate key. | 57,604 / 178,660 |
| [R5](R5/README.md) | Incremental tree traversal and a new stack guest implement twice-left-minus-right with clamping at each node through depth 16. | 71,315 |
| [R6](R6/README.md) | A reverse pass computes byte differences from the initial memory. Every store excludes the first byte, including interrupted executions. | 29,973 |

The byte counts include the generated statement and application lemmas.
The R5 figure excludes additional control runs. The linked results record
the first successful proofs, work needed and both prescribed controls.
All eight controls were distinguished from the valid implementations.
In R2 the incorrect guests pass their own operational references and are
then proved incompatible with the common output. The other proof refusals
are accompanied by concrete counterexamples. Changing only a lane projector
also invalidated the binding for the unchanged caller.

The four opened development targets also pass under the documented
conditions. [E2](../observation/README.md) uses the fixed-bin scatter guest.
[E4 and E6](../component/README.md) require an initialized component slice.
[E5](../stream/README.md) links the SIGIL kernel to a checked executable
Lean driver. The original attempted guest layouts and host refusals remain
unchanged.

The independent reviewer repeated the new proofs and ran compiled guests
with an isolated no-grant Wasm harness. For each R4 implementation this
covered 12,289 exact and 12,289 one-short invocations, including every
length. A second R5 maximum-depth tree produced 107 in both the Wasm and
Lean models. The fixed fixture produced 45. Both consumed 655,359 units.
These are local tests under the stated assumptions, with no production
host or platform guarantee.

## Precommitted protocol

1. Preserve the [original ledger](../qualification/README.md) including all
   four misses. Keep E1 and E3, their two implementations each and the
   unchanged-caller dependency test. A passing refusal earns no task credit.
2. Before changing verifier code, an independent curator sealed R2, R4, R5
   and R6 and supplied [hashes](../requalification.sha256). Commit
   `bfe06ce5` contains only these commitments.
3. Reprove the opened E2, E4, E5 and E6 targets as development regressions.
   Require both sorts to meet a single final-byte specification, two actual
   searches on 4,096 immutable bytes plus a key, a checked executable driver
   for every expression through depth 16, and mutation within existing
   exclusive capacity, respectively. Include the checks for failure and
   resource exhaustion. Freeze the additive machinery before opening R.
4. Permit fresh SIGIL sources, contracts, bindings, proof data, regression
   tests and developer lemmas on the fixed APIs. No post-reveal compiler,
   verifier, trusted semantics, allowlist, runtime, limit or API changes
   may earn credit. Record misses, then require a new independent challenge
   for any feature that needs such a change. Never execute packet text.
5. Require positive proofs, a wrong-result and a distinct boundary or failure
   control for every challenge. Distinguish semantic counterexamples,
   unproved goals, unsupported inputs, stale evidence and resource failures.
   Record effort, proof size, first successful verification and dependencies.
   Rerun earlier checks and independently verify the results. Count the
   six active tasks, four multi-module tasks and four pairs separately.

## Freeze and replay

The candidate commit `977f3a43` precedes the opening at 23:41:24 UTC.
The [freeze](freeze.json) covers 162 files including the 14 first-round
verifier files, all three extensions, the original qualification fixtures
and precommitments. Each packet was checked before its contents were read
for implementation. The answer commit `157ef358` adds fixtures and required
CI steps without modifying that frozen interface. No checker changes were
requested after opening.

Run the [ordinary build](../README.md) and the original qualification test,
then the mandatory additions from the repository root.

```sh
d=tools/contracts/broad
python3 -ISB "$d/component/test_component.py" -v
python3 -ISB "$d/observation/check.py"
python3 -ISB "$d/stream/test_stream.py" -v
python3 -ISB "$d/requalification/verify_freeze.py"
python3 -ISB "$d/requalification/R2/check.py"
python3 -ISB "$d/requalification/R4/test_count.py" -v
python3 -ISB "$d/requalification/R5/test_r5.py" -v
python3 -ISB "$d/requalification/R6/test_delta.py" -v
```

The local baseline replay against `211fcc65` retained all 568 observations.
Ordinary, capture and pilot security runs each passed 324 tests with one
existing ignored generator. All 24 backend parity tests passed. Prior
contract and guest checks passed, including all eight original E groups.
The family replay again covered 2,386 roots and 23 witness modules,
44 artifacts, 29 byte equalities, 12 linkage proofs, 2,752 invocations
and 26 shared family theorems. No production files, proof pins, grants,
permissions, solver configuration, execution policies or resource limits
changed. No hosted CI result is claimed.

## Interfaces frozen for this round

The original [Stage E route](../README.md) and its 14 original pins stay
in force. Additive interfaces are the [slice component](../component/README.md),
[logical observations](../observation/README.md) and
[streaming composition](../stream/README.md). All are local, conditional
and Public only. A reviewed developer can compose regenerated statements
with checked lemmas in fixed repository tests. Neither a user nor an
evidence file can supply proof code to the verifier.

For the slice interface, compare each actual compiled export
with its numeric state machine. A caller supplies an initialized read-only
slice or an exclusively owned slice with no aliases. Ownership and physical
resources are conditions on the caller. For observations, retain the full
ordered trace check for each implementation and compare only what the
specification declares observable. For streams, include executable traversal,
serialization, packet layout, guest, outputs, costs and termination. Neither
a new host driver nor any capability is installed. All authenticated
execution and release checks remain outside this experiment.
