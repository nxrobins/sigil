# E2 · Stable priority ordering

The two input bytes of a record are its priority in 0–7 and its unsigned
payload. The input contains 0–256 records. Both tools import the projection
from another module. The reference order is the concatenation of eight
stable filters in priority order. Equal payloads with equal keys still have
their original multiplicity.

The first [counting implementation](../E2/bucket.source) uses dynamic word
slots in a second allocation. That attempt remains outside the verifier's
supported layout. A fixed-bin scatter and the initial insertion implementation
both passed through the frozen public interface. The original attempt and
both wrong implementations remain regression inputs. No verifier code was
changed to handle them.

| Measure | Insertion | Fixed-bin scatter |
| --- | ---: | ---: |
| Generated proof bytes | 59,412 | 70,534 |
| Local transcript bytes | 80,893 | 167,761 |
| Emit, seconds | 3.21 | 4.01 |
| Fresh replay, seconds | 3.25 | 3.96 |
| Path constructors | 8 | 13 |
| Cooperative units for m records | 3m + 1 + strict inversions | 3m + 35 |

These are single local samples under concurrent work. The insertion proof
first failed because an invariant used remainder on an unconstrained signed
register. Its parity test now adds 2^63 mathematically, outside executable
arithmetic. This makes the dividend nonnegative even before the induction
hypothesis. The scatter proof passed on its first generated statement.
Total author effort spanned about seven minutes of concurrent local work
through the separate path lemmas.

* Insertion holds the sorted prefix and shifts strictly larger predecessors
  right, retaining the position after all equal priorities. The model reads
  pairs in reverse order when shifting.
* Scatter reserves 8,208 bytes. Bytes 0–4095 relative to the allocation are
  the gather window. The next 4,096 bytes form eight 512-byte buckets. The
  last 16 bytes contain the little-endian counts. At every proper prefix fewer
  than 256 records have been inserted. The guard against overflow therefore
  cannot drop a valid record. A count of 256 is representable at the end.
* [Stable.lean.in](Stable.lean.in) proves the reverse shift and the per-bucket
  accumulation agree with exactly the same stable list function. It also
  proves permutation, duplicate counts, bucket capacity and count recovery.
  Each additional local lemma is checked against its own freshly generated
  statement. For all legal lengths the checked branch constructors compose
  into a complete modeled run with the packed return and the stated cost.
  The insertion cost counts the shifts, one for each strict inversion.
* The JSON machines differ because the algorithms make different writes.
  Their relationship to the list representation, especially which initialized
  cells represent a bucket or the insertion prefix, remains a manual review
  obligation. The path theorem concerns the packed pointer, length and
  cooperative costs. It does not itself read back the output list.
  This is conditional algorithm and guest evidence, outside strict credit
  for two implementations of a single frozen operational contract.

Run `python3 -ISB tools/contracts/broad/qualification/stability/check.py` from
the repository root. It checks 14 arrays per implementation at the predicted
budget and one unit short, including repeated identical rows, reversed ties,
and full capacity. Two newly bound incorrect guests must fail at the proof
stage. The separate source and packet comparisons in the qualification suite
retain the original results.
