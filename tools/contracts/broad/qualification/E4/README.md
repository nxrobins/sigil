# E4 interval search

Run `python3 -ISB tools/contracts/broad/qualification/E2/blocked.py E4` from the repository root.

**The full challenge remains unsupported.** The first byte is the key. The rest of the immutable input is the sorted array. The output is the slice beginning just after the key whose length is the insertion index. This encoding distinguishes index zero from the end index and requires no writable guest memory. Both [iterative](iterative.source) and [recursive](recursive.source) variants use the imported midpoint helper. The [original reference](upper.contract.json) covers one through 4,097 raw bytes, including the key and all 4,096 permitted data bytes. The frozen checker refuses both with `unsupported: input size` before path generation. The ordinary host successfully handled both maximum-length tests. The public interface places the 4,096-byte limit on the entire input. A different compressed representation would also need its own correspondence proof.

The recursive component reads an array element in every nonempty interval. Even a one-element interval independently triggers `memory-dependent summary` under the frozen pure-summary rule. There is no matching entry loop cut for a recursive call. No assumptions about the contents of caller memory are added to obtain a verdict.

## Separate bounded regression

Only the upper endpoint changes in [bounded.contract.json](bounded.contract.json), from 4,097 to 4,096 raw bytes. This supports up to 4,095 data bytes. The iterative source, imported helper and proof hints are unchanged. A loop test costs one debit, and a nonempty step costs one additional helper call. The same total holds for the recursive implementation, where the first call costs one and every nonempty step makes two calls. The bounded proof applies to the iterative component. The recursive attempt still refuses with `missing loop binding`.

[The independent reference lemma](upper.lean.in) proves that both successor intervals have strictly smaller length. For an arbitrary finite nondecreasing sequence and index `j` inside it, `j < result` holds exactly when `xs[j] ≤ key`. This characterizes the required insertion point including empty arrays, duplicates and absence. The lemma is appended only during a local developer test. The correspondence of its mathematical recurrence to the data-only reference is reviewed. This does not extend the verified guest domain.

| Bounded attempt | Guest bytes | Generated Lean bytes | Result |
| --- | ---: | ---: | --- |
| Iterative | 597 | 25,297 | Emitted 42,674 evidence bytes in 2.429 s, replayed in 2.190 s |
| Recursive | 657 | 0 | Missing loop binding in 0.240 s |
| Wrong | 597 | 26,144 | Lower-bound comparison refused in 2.198 s |
| Boundary | 588 | 25,307 | Nonshrinking interval refused in 2.198 s |

The first independent lemma draft used an unavailable tactic. A second draft retained a dependent induction premise. Factoring the terminal case into its own lemma resolved both issues. Only the checked final lemma is replayed. The replay rechecks actual bytes, evidence, statement identity and permitted axioms at the original limits.

The complete harness took 12.315 seconds locally. Both correct implementations ran on four committed examples and two 4,096-element arrays. Including the wrong answer, all 13 funded runs matched their individual predictions and all 13 one-short runs exhausted fuel. The boundary variant on one zero compared with key zero still exhausted 64 units. A passing harness does not earn the full E4 qualification.
