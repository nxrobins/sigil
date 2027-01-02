# R4 · Multiplicity over a borrowed sorted slice

The two [challenge](../R4.json) solutions import the same midpoint helper.
The key is a separate scalar. A 4,096-byte array retains all its positions.
The common [contract](Count.lean.in) sums equality indicators directly over
the original bytes. It requires a complete visit from the empty entry cut,
a matching generated run, the count in 0..n and the same memory after
success or any budget stop. Both operational contracts apply to arbitrary
bytes. Sortedness enters only in the proof that pruning preserves the sum.

* The [iterative solution](iterative.source) performs two binary searches.
  [Its proof](iterative.lean.in) subtracts the number strictly below the key
  from the number at most equal to it. Each split costs two debits. Each
  loop exit costs one.
* The [recursive solution](recursive.source) compares a real byte at every
  nonempty midpoint. On the first equality, it counts one, recurses left
  and carries the entire right interval as a continuation in two scalar
  arguments. It resumes that interval when the left one is finished.
  In a left search another equal midpoint forces the whole block from
  the midpoint to the upper bound to be equal. In a right search the
  symmetric block is forced equal. The [recursive proof](recursive.lean.in)
  counts the midpoint and that remaining subinterval by their exact width,
  then recurses on the other subinterval. Thus it can count both children
  without making redundant probes in a known uniform block.
  There is one entry debit, two per split and one to resume a pending
  interval. The latter can occur at most once.

Both use the frozen [slice checker](../../component/README.md) unchanged.
The operational references differ. Both discharge the same observable
`Multiplicity.Contract` and use `halves` to bound both children by half
the parent width. Each descent shrinks. Resuming a suspended child can
increase the current width, so the full recursive measure is twice the
sum of active and pending widths plus the phase (2, 1, 0). Tail position
is checked. Physical stack sufficiency remains an assumption.

## Replay

```sh
python3 -ISB tools/contracts/broad/requalification/R4/test_count.py -v
```

The [wrong result](wrong.source) returns the upper boundary only. On the
singleton 0 with key 1 it returns 1 instead of 0. The [endpoint control](boundary.source)
drops the final match. On the singleton 0 with key 0 it returns 0 instead
of 1. Both altered guests pass ordinary checking under their own fresh
bindings. Their pinned path statements have an incorrect terminal value
and fail the original obligations. A failed proof alone is inconclusive.

| Local measurement | Iterative | Recursive |
| --- | ---: | ---: |
| Exact guest bytes | 642 | 958 |
| Generated statement bytes | 49,114 | 168,892 |
| Final combined proof bytes | 57,604 | 178,660 |
| First verified operational run | 2.628 s | 5.739 s |
| Time after reveal to that run | 1 min 57 s | 2 min 3 s |
| Time after reveal to the complete count theorem | 3 min 36 s | 4 min 40 s |

The original two sources, hints and operational references both verified
on the first attempt. The application lemmas needed arithmetic case splits,
read-address normalization and removal of a zero rank term. The full proofs
first checked in 3.998 and 10.397 seconds. A final shared lemma makes the
strict child bounds explicit. No change to an API, trusted file or limit
was requested. No guest runs inside the component checker.
