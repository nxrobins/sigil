# E2 original sorting pair

Run `python3 -ISB tools/contracts/broad/qualification/E2/blocked.py E2` from the repository root. This also identifies the [shared refusal harness](blocked.py) for E4, E5 and E6. It checks the frozen verifier source identities and the selected original challenge digest. No reference code in a packet is executed. The reproducible checks require the ordinary solver-enabled CLI, observer and pinned Lean.

The input contains pairs of bytes, priority then payload, in original order. For zero through 256 records, priorities range from zero through seven and payloads span the full byte domain. Both implementations import the same priority projection. Modulo eight preserves each legal priority. Both retain the order of ties.

The initial [bucket implementation](bucket.source) accumulates byte counts in eight machine words, converts them to offsets, and scatters records in input order. [Insertion](insertion.source) shifts only strictly greater records. The scratch allocations and writes differ. On the legal empty instance, both return the same packed empty slice. Bucket also allocates a 68-byte array and performs word stores. Insertion allocates only the one-byte result arena. The frozen machine executes these entire concrete paths without residual obligations. Its ordered-change comparison produces a false obligation even before any nonempty input is considered. Costs also differ, with 12 and one debit respectively. The first proof strategy therefore failed at the shared trace requirement. This is not a claim of an incorrect sorted result. A single exact scratch trace cannot describe both executions. The [separate operational proofs](../stability/) and common algorithm lemma provide additional evidence under their stated representation assumptions.

| Subject | Guest bytes | Runtime check |
| --- | ---: | --- |
| Bucket | 1,201 | All three committed instances, 256 equal priorities and 256 mixed records |
| Insertion | 820 | Same five cases |
| Wrong | 864 | Reorders equal-priority payloads 7 and 2 |
| Boundary | 1,028 | Drops one of two identical records |

The first harness run took 0.889 seconds on the local macOS host. All 12 ordinary executions returned their predicted results. The same inputs with one debit less all stopped with R801. These checks include the two deliberately wrong answers. The separate `stability/check.py` tests the wrong and boundary implementations against the insertion reference. The initial trace incompatibility remains recorded. No checker, host, grants or limits changed.
