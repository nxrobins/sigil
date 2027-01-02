# Stage F qualification

**3/3 first-attempt passes on the frozen service API.** The three tasks are
typed, executable Lean supervisor models. The [development service](../README.md)
also links a compiled SIGIL component. The tasks do not establish general
source-to-host correspondence, live actor execution or production readiness.
The language inventory and all execution gates are unchanged. M8 remains paused.

## Protocol and evidence

The [original commitments](../../qualification.sha256) predate the Stage F
implementation. Commit `0b71f77af2e370416cc5d3f0765f362a953f51dc` froze the
337 inputs before the three packets were opened. The freeze
was made on a separate local checkout while the original host and actor
workflows replayed the A–E baseline. The branch subsequently fast-forwarded
to that exact commit.

The [current manifest](freeze.json) records two changes since the blind run.
Four links in the service, actor and storage README files now point to the
shipped [host replay](../../../effects/host_replay.py) and
[actor replay](../../../effects/actors.py). The separate [fixed-family replay](../../broad/FAMILIES.md),
its tests and its guide changed to reduce Linux memory use while checking
the same proofs. This replay does not participate in the three service proofs.
The [regression test](test_qualification.py) pins the current manifest and
reconstructs both earlier digests by restoring the two sets of three entries.
All 337 files still require exact matches, including the original Stage F
checker. The three challenge commitments are unchanged.

The authors supplied new types, initial states, import contracts, executable
drivers, postconditions and checked lemmas. Each instance uses
[Core](../Core.lean.in) directly. Its steps specify the task's observations.
For example, F1 permits empty chunks and F2 counts a denied local operation.
Substituting the development read or storage adapter without proving those
conditions would change the task. No checker, allowlist, bound, proof tactic
or earlier task changed for these proofs.

| Task | Source bytes | Checked bytes with Core | Task roots | First proof after reveal | Local replay |
|---|---:|---:|---:|---:|---:|
| [F1](F1.json) · [zero-terminated input](F1.lean.in) | 10,927 | 21,064 | 13 | 103 s | 1.15 s |
| [F2](F2.json) · [ordered updates](F2.lean.in) | 11,324 | 21,461 | 8 | 142 s | 1.21 s |
| [F3](F3.json) · [alternating dispatcher](F3.lean.in) | 10,045 | 20,182 | 15 | 134 s | 1.13 s |

Times are observations from concurrent local development. First proof means
the first complete task proof including controls. F1 subsequently gained
explicit split and marker lemmas and concrete faulty transcripts. Sizes and
replay times refer to the final proofs. Initial Lean elaboration, case
analysis and simplification errors were resolved in the new proof files.
There were no unsupported packets, changed targets or replacement draws
in this round. Preserve [Stage E's original misses](../../broad/qualification/README.md)
and [separate replacement results](../../broad/requalification/README.md).

### F1

The input is a list of byte chunks and one explicit EOF or failure marker.
The driver has the finite chunk count as an upper bound and checks its
external grant before the first request. The bound is structural. No
provider request is needed to learn it. Every legal prefix consumes
exactly its replies from the supplied history and extends to the same
result. A chunk containing zero counts once in full. Only bytes before its
first zero appear in the result. Empty chunks count as attempts. Without
a zero the marker counts once, and a failure preserves all earlier data.

`reject_overread` disproves a transcript that reads the marker after a
terminating chunk. `reject_denied_count` rules out both a denied answer
with one attempt and a provider contact without a grant.

### F2

[The write contract](F2.md) specifies a persistent byte map within the
batch. Every allowed prefix preserves the last successful assignment to
each key. The output is strictly sorted. Local denial counts as an attempt
and makes no provider request. Both failure and denial stop the batch.
Two altered adapters are checked against the same report specification.
Rollback loses a committed overwrite. Publishing a denied value creates
an ungranted entry. Both violate the contents equation.

### F3

Two fixed FIFO queues contain tags of any one type. Sender 0 starts
preferred. Fallback is permitted only for an empty preferred queue. Each
receipt sets preference opposite the actual sender. Conservation holds
at every cut, including repeated tags. The delivery count is the minimum
of the number of opportunities and the initial total, so sufficient
opportunities empty both queues. An idle observation adds no receipt and
leaves preference unchanged. The negative cases disprove draining sender
0 first and toggling preference from the wrong sender after fallback.
There are no new arrivals, restarts or hidden fairness assumptions in F3.

### Independent validation

A separate reviewer checked the exact packets, proof statements, freeze
and refusal reasons. Independently implemented references agreed with the
three drivers on 298 histories, comprising all ten supplied examples and
96 fresh cases per task. The comparisons also inspected F1's provider
calls and unconsumed history, and F2's provider contacts. The packet
reference strings were never executed. Nine additional [fixed comparisons](Comparison.lean.in)
are required in CI. The finite samples supplement the universal proofs.

All three tasks assume sufficient memory and the stated total responses.
None declares a guest or service meter. The development adapters exercise
denial, budget exhaustion, interruption, loss and recovery separately.
A task proof never furnishes grants or proves lasting disk persistence.

## Replay

```sh
python3 -ISB tools/contracts/service/qualification/verify_freeze.py
python3 -ISB tools/contracts/service/qualification/test_qualification.py -v
```

Each run checks all three packet hashes. It recomputes the exact statements,
14 shared Core roots plus the task roots, and compares every dependency
report to [the reviewed results](results.json). The independent comparisons
recheck the joint statement and 53 roots. A missing root, changed statement,
unexpected axiom, timeout or mismatched commitment fails the check.
