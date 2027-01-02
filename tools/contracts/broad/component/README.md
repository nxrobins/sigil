# Slice component contracts

Use this additive offline interface for a Public component that receives
a pointer, a length and optional scalar arguments. The entry point must
be a guest function other than the host tool export. It must pass ordinary
solver checking. There is no new host ABI, invocation right, input limit,
capability, fallback or production certificate.

```sh
d=tools/contracts/broad/component
e="$d/examples"
python3 -ISB "$d/check.py" "$e/recursive.source" "$e/upper.contract.json" \
  "$e/recursive.hints.json" "$e/recursive.review.json" --entry bounds__upper
python3 -ISB "$d/test_component.py" -v
```

Use the existing [build and capture process](../README.md) first. Inspect
an exported component with the original `prove.py --inspect`. Supply a single
local source with all modules. Replace the review argument with `--propose`
to print a proposed source, entry, guest, contract and hints binding. Review it
outside the tool. As in the original verifier, the review is unsigned.
`--statement` emits a candidate statement without checking it. `--emit` checks
the statement and emits a local transcript containing source-derived data.
`--evidence FILE` repeats capture, ordinary verification, generation and Lean
checking and compares every byte. None of these commands runs the guest
or accepts proof code. The review, local tools and checkout must be trusted.

## Declaring a call

The caller chooses a single initialized allocation beginning at the observed
initial bump pointer `p`, above static data. There are no other live aliases,
concurrent callers, reentry or allocation changes. The caller retains the
same allocation for the duration of the call. Its byte length `n` must fit
the first page and the unchanged 4,096-byte limit. Subsequent parameters
are signed i64 scalars. The compiler capture supplies the actual export type.
All reads and writes are checked against the one allocation. There are no
indirect calls, allocator imports in use, global instructions or region
releases in this profile.

* `borrowed` has an empty `writes` list and a scalar `return`. The entire
  slice is immutable. A byte key is an argument, leaving the whole slice
  available for data.
* `owned` takes an ordered pair of range parameter names in `writes`.
  Each ranges from zero through the maximum length. The ABI also requires
  `0 ≤ lo ≤ hi ≤ n`. The component has exclusive access. It may issue
  single-byte stores within that half-open range only. A `slice` result
  must pack the very same pointer and length. No setup copy, new region,
  grant or ownership transfer from host input occurs. The caller supplies
  exclusive ownership as a precondition. This checker cannot establish
  that an arbitrary host or external source language respects it.

Use the [existing reference grammar](../README.md) with version 1,
a positive revision, `params`, `body` and `states`. A state contains
`params`, `invariant`, `rank` and `body`. There are no area declarations.
Hints give version 1, nonnegative constant `fees` and one entry per
state in `heads`. Each head names its `state` and `locals` register-expression
pairs and either a loop `pc` or one recursive function index `tail`.
One step is checked per segment. Recursive calls must borrow read-only
memory, bind every argument, decrease rank and forward the result
immediately, optionally through one local. The callee starts with fresh
zero locals. Caller and recursive transfers each pay the actual emitted
charges. No assumed recursive return is used. Sufficient physical stack
is a platform assumption. These are ordinary guest calls.

## Adding an audited application lemma

The fixed renderer emits `Broad.Move` constructors. The arguments include
the input tuple, absolute frame endpoints, initial cut, pre-memory, next
cut, ordered edits with debit positions and the edge. Empty lists indicate
entry or return. Other lists begin with the loop PC or −1 for a recursive
cut. The renderer binds each referenced read to the current memory.
Unbound locals are arbitrary. `Safe` checks the guarded edges and writes.
`Visit` threads actual memory and ranks. `visit_correct` gives the completed
frame and `Run`. `every_budget` covers success and a stopped prefix with
a genuinely unpaid debit. A stopped prefix can retain earlier in-range
writes. There is no rollback assumption.

For a stronger application statement, add reviewed developer lemmas as
fixed repository tests using these definitions. Construct visits starting
at entry over the full domain. Prove the observable result, including
the final memory for writable calls. Reproduce the exact statement digest
from a successful transcript before appending lemmas, recheck the combined
file with the same resource limits, fail on warnings and audit all roots.
The verifier has no option to load such a file. See
[search](examples/Search.lean.in) and [rotation](examples/Rotate.lean.in).
The search's prefix equivalence determines the exact number of values at
most the key, even for ties. Its two guests share one contract and cost
two units per split plus one overall. The interval proof bounds each
search by 13 splits, hence 27 units, across the entire domain. The rotation costs the range width.

All claims inherit the [conditional guest proof boundary](../README.md).
Trusted steps include compiler correspondence, machine and path extraction,
rendering, identity of the reviewed tools, calling convention and coverage.
Lean checks the generated obligations and exact wire reconstruction.
There is no general proof of the Python translation or of host admission.
