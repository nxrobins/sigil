# R2 · Centre-out dispatch

Both SIGIL guests meet the same [observable contract](Common.lean.in) for
every list of 0–256 public records, including repeated identical records.
Each record occupies two bytes, a lane from 0 through 7 and a payload from
0 through 255. [Dispatch](Protocol.lean.in) concatenates stable filters
in the explicit order 3, 4, 2, 5, 1, 6, 0, 7. The proof also establishes
permutation of the original records. Both guests import the same
`lane::position` function. Finite kernel checks relate its arithmetic
to the specified order and prove the inverse identities.

Run the [Stage E build](../../README.md) first, then from the repository root

```sh
python3 -ISB tools/contracts/broad/requalification/R2/check.py
```

The test uses the [frozen observation interface](../../observation/README.md).
It verifies each separate operational reference, repeats the statement
generation, checks the review and statement digests, then checks the fixed
local lemmas and audits the named roots. It exercises the ordinary solver-on
ephemeral CLI on 25 inputs per positive guest and one per negative, each
with exact and one-short fuel. Inputs include all four examples, both
counterexamples, all lanes at capacity and mixed arrivals. The 104 trials
check output, consumed units and empty entry grants on success and R801 at
one unit short. The packet's reference text is never executed.

## Proofs

For `m` input rows let `n = 2m`. The input starts at 1024. Both guests
return a packed pointer to `1024+n` and a byte length of `n`. The proof
reads that exact window in the final heap and compares it to every byte
of the mathematical sequence. Each inductive prefix carries both the
generated heap-machine execution and the corresponding broad branch
witness with equal accumulated debits. The final branch supplies the
packed return. Every continuation decreases rank, and the constructed
paths cover the entire stated domain. All budgets below the price stop
with no returned slice and the budget spent. All larger budgets, including
the exact price, return the proved slice with exactly that charge.
The disjoint memory frame, including immutable host input, holds in both
cases. Public output and price are independent of initial scratch bytes.

* [Selection](selection.source) makes eight complete forward scans.
  Its [proof](selection.lean.in) appends a pair only at the dispatch rank
  selected by the projection. The guest reserves 4,096 bytes to accommodate
  the conservative operational bound of 512 more bytes per pass. It uses
  no auxiliary counters in that region. On valid inputs only the first
  `n` bytes receive rows. The price is `16m+17` cooperative units.
* [Histogram](histogram.source) reserves 528 bytes. The first 512 are
  the output capacity. The last 16 are eight two-byte little-endian
  counters, disjoint even at maximum length. The [proof](histogram.lean.in)
  establishes that each counter starts at zero, reaches the lane count,
  and is replaced by the sum of all preceding counts. The scatter scan
  advances each cursor once per matching arrival. It proves that the
  guarded write always occurs on valid records, the cursors stay within
  their own ranges, and the final initialized ranges concatenate to the
  specified order. A count or final cursor of 256 fits. The price is
  `4m+28` cooperative units.

## Negative controls

The two incorrect guests have their own freshly bound operational contracts
and pass those checks. [A checked evaluation lemma](Counterexample.lean.in)
shows that neither can meet the shared postcondition on its witness at
**any** rank or price. Each positive prediction is independently compared
with the ordinary CLI on the same input. The evidence does not depend
on a failed tactic.

* [Wrong priority](wrong.source) swaps the positions of lanes 4 and 2 in
  the imported projection. The test compares the unchanged caller and
  requires the original binding to be refused. For `[(4,1),(2,3)]`, the
  [proof](wrong.lean.in) observes `[(2,3),(4,1)]` at budget 49.
* [Last lane](boundary.source) scans backward only on the last dispatch
  pass. For `[(7,255),(7,0)]`, the [proof](boundary.lean.in) observes
  `[(7,0),(7,255)]` at budget 49.

## Local first checks

The [commitment](../../requalification.sha256) preceded the
[frozen interface](../freeze.json). Opening was at 23:41:24 UTC on
2027-01-01. The first four operational proofs all succeeded on the first
submitted reference. During lemma development the shared proof needed
explicit cast and bound steps. Selection needed a redundant simplification
removed and two bounds made explicit. The histogram proof needed the
zero-prefix case applied with the correct length abbreviation. The
frozen implementation, profiles and limits stayed unchanged.

| Case | Operational bytes | First emit UTC | Emit seconds | First complete Lean check UTC | Lean seconds | Combined bytes | Integrated proof seconds |
| --- | ---: | --- | ---: | --- | ---: | ---: | ---: |
| Selection | 63,057 | 23:42:29 | 2.981 | 23:44:32 | 5.414 | 94,218 | 7.672 |
| Histogram | 113,010 | 23:42:34 | 4.850 | 23:46:31 | 8.689 | 154,940 | 12.312 |
| Priority control | 102,792 | 23:46:53 | 4.892 | 23:47:22 | 5.419 | 129,318 | 9.529 |
| Last-lane control | 153,727 | 23:47:00 | 6.230 | 23:47:32 | 7.482 | 180,817 | 11.791 |

The first complete Lean checks used the emitted statements and local
lemmas. Combined byte sizes use the integrated harness including its
inter-file newlines. Integrated proof times include regeneration and
the extra Lean check. The first full test, including the runtime and
stale-binding controls, completed at 23:48:48 UTC in 44.073 seconds,
7 minutes 24 seconds after opening. These are local measurements under
concurrent work. The conditional compilation, extraction, rendering and
operational correspondence assumptions of the frozen model apply. No
execution authority or change to M8 follows.
