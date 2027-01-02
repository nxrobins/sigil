# R6 · In-place byte deltas

Run the [component prerequisites](../../component/README.md), then from the root run

```sh
python3 -ISB tools/contracts/broad/requalification/R6/test_delta.py -v
```

[The guest](delta.source) walks backward from `hi`. At index `i` it still
sees both original bytes. The added 256 keeps the signed dividend positive
and leaves the result modulo 256 unchanged. Each store costs one debit.
The final loop condition costs one more, giving `max(1, hi - lo)` in all.

[The application proof](Delta.lean.in) constructs a `Broad.Visit` from the
actual initial memory for every `0 ≤ lo ≤ hi ≤ n ≤ 256`. Its final memory
uses mathematical subtraction of original bytes modulo 256. Every modeled
edit satisfies `lo < index < hi`. The proof covers all interrupted prefixes
and produces a stopped prefix for each insufficient budget. Earlier edits
may remain. Empty and singleton ranges permit no stores.

The returned word decodes to the original pointer 1024 and length `n`.
The frozen owned-slice profile fixes the allocation and capacity throughout.
There is no allocation, replacement copy, release, grant or host input access.
The proof assumes an initialized exclusively owned caller buffer and the
[conditional correspondence and coverage assumptions](../../README.md).
There is no new execution authority.

## Controls

Both changed sources receive fresh bindings to the unchanged contract.
Both reach Lean and return `Refused: unproved: path obligations`. The second
variant moves the loop header to instruction 25. Separate fixed Lean
calculations check these hand-expanded counterexamples. The tests do not
execute either guest or any packet text.

* Ascending stores on `[255,0,0]` over `[0,3)` read the already encoded 1,
  making the last byte 255 instead of 0.
* Including an in-bounds upper endpoint on `[4,7]` over `[0,1)` changes
  the second byte to 3. The singleton must leave 7 unchanged.

## Local observations

The interface was frozen at `977f3a43`. All times below are UTC on
2027-01-01. The packet opened at 23:41:24. This author first inspected it
at 23:42:26. The first generated proof succeeded at 23:42:59. After
normalizing subtraction in the recursive call, the full-domain application
proof first succeeded at 23:43:37. Both compiler controls passed at
23:44:13. The final suite including the mathematical counterexamples
passed all three tests at 23:45:22 in 8.402 s.

The guest has 552 bytes. The generated statement has 24,123 bytes, the
fixed Lean additions 5,850 bytes and the combined check 29,973 bytes.
A repeat emission produced the same 37,672-byte transcript in 1.868 s.
Regeneration with `--evidence` took 1.850 s on this machine.
The tests match the regenerated statement digest before appending the
lemmas and audit all four roots under the frozen limits.
