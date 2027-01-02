# E4 · Upper bound by interval splitting

**The original monolithic attempt remains blocked.** The [original task](../E4.json)
accepts a sorted array of up to 4,096 bytes and a separate byte key.
The direct encoding needs up to 4,097 input bytes. The frozen tool limit is
4,096. The unchanged recursive search also reads guest memory, outside the
pure recursive summary rule. The direct [sources](../E4/) and their
refusals stay in the qualification run.

This additional result uses a public scalar interface taking the key and
three bytes. Both implementations share one [reviewed reference](upper.contract.json).
The [iterative](iterative.source) and [recursive](recursive.source) programs
have the same contract digest and distinct byte images. Their imported
midpoint function splits the three-element interval. The left or right
singleton is examined next. The loop really executes its update, and the
recursive helper calls itself with a strictly smaller size. A separate
body proof checks its summary for all sizes from 1 through 3. No memory
assumption or sortedness assumption enters the scalar checker.

[Reference.lean.in](Reference.lean.in) uses both programs' actual generated
`Broad.Branch` relations in two compositions for all sorted input lengths from
zero through 4,096. Results count every element less than or equal to the
key, including all equal keys. This is the required insertion index.

* **Search** takes a midpoint of the remaining interval and passes its byte
  three times. The actual modeled call must answer 3 or 0. A 3 removes the
  left half including the midpoint and advances the absolute offset. A 0
  keeps the left half excluding that byte. The proof establishes midpoint
  bounds, strict shrinkage for both successors, an absolute result within
  bounds and at most 13 calls. It handles empty intervals without a read.
* **Batches** adds local ranks in triples. A final incomplete triple is padded
  on the left with zeroes. The subtraction of the padding length is justified
  by the nonnegative key. This alternative visits every triple.

Both theorems use a fresh `Broad.Run` witness per call and include exact
cooperative budget success and failure predicates for the sum of kernel
prices. The iterative kernel costs three units, the recursive one four.
The **outer driver is a Lean composition**. Its own indexing, control and
cost are outside the generated SIGIL guest claim. These proofs do not cover
an executable driver or replace the original guest refusal.

Both new kernel proofs passed their first CLI attempts, about five minutes
after first opening the challenges. The iterative proof was 15,117 bytes
and took 1.567 seconds. The recursive proof was 18,339 bytes and took
1.914 seconds. A first draft of the composition needed a natural-number
power simplification in Lean. The final proofs use the unchanged settings.
Moving equal elements to the wrong side and recursing on an unchanged
singleton both leave obligations unproved under fresh candidate bindings.
