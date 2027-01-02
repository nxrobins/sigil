# Public output observation

Run the [Stage E build](../README.md) first. From the repository root, run

```sh
python3 -ISB tools/contracts/broad/observation/check.py
```

This checks two positive proofs, two proofs of counterexamples, two
unsupported shapes and the original 14 exact-budget and one-short trials
for each implementation. The command prints combined proof sizes and
SHA-256 digests. It only uses local repository fixtures. The observation
library has no command for taking a submitted proof or running a guest.

## E2 result

Both [insertion](../qualification/stability/insertion.source) and
[fixed-bin scatter](../qualification/stability/scatter.source) meet
[one postcondition](Records.lean.in) on every list of zero through 256 pairs
of a priority in 0–7 and a payload byte. Each imports the priority projection.
The first counting guest with a second dynamic allocation remains outside
the original proof. This is an extension after opening the six challenges.
The [original ledger](../qualification/README.md) stands.

The shared `Records.Correct` requires a frozen operational run with the same
packed result and price, and a complete execution of the generated heap
machine. For any byte-valued initial memory containing the ordered input
pairs at 1024, the high and low parts of the packed result give the pointer
and exact byte length. Reading that full window in the final heap gives
the encoding of `Stable.sorted`, the eight stable filters concatenated in
key order. The result applies to all initial scratch contents. Disjoint
memory, including the input, is preserved on success and on interruption.
There is no claim that private scratch bytes, write order or prices coincide.

* [Insertion](insertion.lean.in) follows the outer prefix and each predecessor
  read. A move copies both bytes and recurses on a smaller prefix. The
  recursive frame leaves the newly shifted pair intact. Equal keys stop
  the shift. The price is `Stable.fee xs.reverse + 1`, three units per row
  plus one per move and a final unit. The private allocation is `n+1` bytes
  for input length `n`.
* [Scatter](scatter.lean.in) initializes 16 counter bytes, then maintains
  the exact two-byte count and initialized prefix in each 512-byte bucket.
  It proves preservation of the other seven buckets on each append, including
  the carry to 256. Gathering reads those same counters and records in
  ascending key order, preserving the source windows while filling the
  output. The price is three units per row plus 35. The private allocation
  is 8,208 bytes.
* The [tie](wrong.lean.in) and [duplicate](boundary.lean.in) controls use
  the original incorrect guests. Each receives a new exact operational
  reference and binding describing its **actual** behavior. Both pass that
  layer. Lean then proves that no rank or price can establish the common
  postcondition on their [witnesses](Samples.lean.in). The first reverses
  two equal-key payloads 7 and 2. The second returns two bytes instead of
  four for two identical zero records. These are contradictions from
  deterministic execution, independent of tactic failure.

## Authoring another repository test

[observe.py](observe.py) and [Observation.lean.in](Observation.lean.in)
are the reusable interface. Author a new fixed test under `broad/`, with
a reviewed source, operational contract, hints and binding produced through
the ordinary [public workflow](../README.md). Import the observation module
from this directory in the test. Call it once per implementation, listing
a common specification file and each implementation's checked-in lemmas.
For example, with `HERE` equal to the new test directory,

```python
observe.check(
    HERE,
    "first",
    [HERE / "Common.lean.in", HERE / "First.lean.in"],
    ["Example.first_correct"],
)
```

Use `#print axioms` for every named root in the same order. The test always
audits the broad subject, deterministic evaluation and generic observation
roots. A new test author can inspect the generated transition definitions
via `observe.checked_machine(HERE, "first")[1].decode()`. The helper requires
a fresh successful proof and matching statement, even for inspection.

* The input files use suffixes `.source`, `.contract.json`, `.hints.json`
  and `.review.json`. Only tool references with input origin 1024 and one
  reference step per loop head are supported. Zero or more contiguous
  leading allocations may depend on the input length and preceding addresses.
  Each segment must charge before any stores. Other shapes fail closed.
* `Machine.State` has `.start`, constructors `.s0`, `.s1`, etc. in hints
  head order with arguments in contract parameter order, and
  `.done pointer length`. `Machine.step n state heap` returns a target,
  natural debit total and ordered byte stores, or no step in a final state.
  Loads after stores see the updated heap. Allocation shape and byte access
  checks remain mandatory in the underlying proof.
* State the logical contract with `Machine.Output n h p bytes cost`, using
  the same function to compute `bytes` in all implementations. Quantify
  over all legal inputs and arbitrary byte heaps satisfying the input
  representation. Include the corresponding broad packed-result and cost
  witness. [Records.lean.in](Records.lean.in) shows this structure.
* Prove each `Machine.Path n from h to h' cost` using `Obs.one`,
  `Obs.Reach.trans` and induction. Every edge must match the generated
  transition and every store must lie within the arena and contain a byte.
  Use `Obs.Holds`, `Obs.append` and `Obs.Holds.keep` to track initialized
  windows. `Obs.output` combines a path to the exact return state with the
  contents proof. It derives the concrete readback, frame and all budgets.
  Below cost the remaining budget is spent, the interrupted segment has
  done no stores and no output is returned. At or above cost the same
  terminal heap is reached with the exact charge. `Obs.Eval.unique`
  rules out conflicting outcomes for the same initial state and budget.

This is a developer-authored test of the conditional model. The ordinary
verifier is unchanged and receives only the established data inputs. The
test harness, local lemma files, model renderer and the original Stage E
compiler, extraction, coverage and correspondence assumptions remain trusted.
Review the test's chosen roots and domain as code. The additional renderer
reads the same digest-checked contract and hints. Its translation to Lean
is outside the proved kernel relation. Each combined script has the same
256 KiB size limit, 45-second Lean deadline, memory and heartbeat bounds,
warning policy and allowed axioms as the original checker. No production
authority, confidentiality release, constant-time property or M8 change
follows from these proofs.
