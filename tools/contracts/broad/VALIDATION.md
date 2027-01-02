# Stage E original verification record

This is the first-round record at `211fcc65`. The
[requalification ledger](requalification/README.md) reports the four
subsequent development proofs and four new blind challenges separately.

The scope is a **local, offline, conditional component proof**. No execution
or publication decision follows from these results. The original six-task
[generality gate](qualification/README.md) remains open. The direct score is
2/6, with 2/4 required multi-module cases and 2/4 required pairs on a common
operational reference. Required refusals are regression tests. Their success
does not count as solving the refused task.

## What changed

The additive tools read ordinary Public inputs, review data and optional
locked package records, produce fresh compiler observations, check path
conditions in Lean and emit local transcripts. The offline contract workflow
runs the new checks and builds the established two-worker proof graph once
for both legacy and family obligations. Its permissions, solver pin, previous
checks and time limit remain in force.

The authorization relation is unchanged. No production code, lockfile, v9
decision procedure, policy, worker, engine, key, grant, release, pilot record
or existing proof pin changed. The verifier never consumes a submitted proof
program or installs or executes a guest. The separate test suite invokes the
ordinary no-grant host on repository fixtures. Transcripts contain compiler
intermediates, symbols, source fingerprints and guest bytes. Keep them local
and handle them with the same care as the input program. They are unsigned.
See [assumptions, proof roots, exclusions and rollback](README.md).

## Local evidence

The comparison starts from the preceding Stage D tree. A local commit froze
the interface before opening any Stage E packet. The [freeze](qualification/freeze.json)
records the verifier file digests. The independent checkers compared all 14
with the local candidate and an export. The original commitments and all six
packets are tracked. No later-stage packet was opened.

| Gate | Observation |
| --- | --- |
| Earlier contracts | Unchanged A–D tests and both compiler profiles passed, including the earlier qualification suites. |
| Stage E development | 3 Rust observer tests and 34 Python tests across capture, packages, family checks, path controls and the hex codec. The inventory regenerates 13 guest proofs under five shared references. |
| Independent challenge replay | All eight replay groups passed in both trees. This includes the original misses and two kinds of negative control per challenge. See the ledger for claim boundaries, proof sizes and timings. |
| Shared proofs | 26 new roots across seven groups, with five semantic controls. The underlying replay covered 2,386 roots, 23 witness modules, 44 artifacts, 29 byte equalities, 12 linkage proofs and 2,752 invocations. |
| Security | In both trees, ordinary, capture and pilot each passed all 324 required tests. The one intentionally ignored fixture generator was unchanged. All 568 cases, 1,235 inventory rows and 98 surface pins matched byte for byte across the six runs. |
| Runtime and pins | 24 self-host backend parity tests per tree, the ordinary pilot and comparison fixtures, compiler identity tests, export manifest, private and public pin tests, functional control and endpoint tests, and both evidence validator self-tests passed. |
| Tooling | Rust formatting, strict standalone observer build, contract Python formatting and lint, workflow parsing, clean export, and the existing Cargo audit with warnings denied passed locally. |

The clean export checks cover the same verifier code and test data. The
three principal family reports matched byte for byte across both trees. The first export
exposed a missing explicit import path in the inventory report. The fix
makes the inventory import explicit. The first in-progress family replay refused
publication after its template changed. A fresh run with stable inputs passed.
One extra pilot run lost its executable during concurrent build activity.
A byte-compared separate copy completed the entire suite without a limit
change.

An earlier host replay also correctly refused its final report after the
qualification commit moved HEAD during the run. All 31 family audits had
finished. Only a new run bound to an unchanged revision can count. The host
and actor manifests, measurements and run-specific logs are local evidence
separate from the code they identify.

## Resource sample

The optional [measurement script](measure.py) took 20 fresh-process samples
per phase per guest on macOS arm64. Both reverse the same 4,096-byte input.
The harness checked the result, grants and fuel of each invocation and the
proof identity of each replay. Timings include process startup. The invocation includes checking the
ordinary certificate. The statement phase includes observing the compiler
again. Full replay includes a fresh Lean check. An initial emit preceded the measured proof samples. OS caches were uncontrolled
and the separate host-model build was active. No measurement timed out.
Each timing cell gives first, median and p95 in milliseconds.

| Operation | One byte per step | Up to two bytes per step |
| --- | ---: | ---: |
| Ordinary check | 19.37 / 17.61 / 18.17 | 20.66 / 18.03 / 18.49 |
| Ordinary invocation | 23.22 / 19.66 / 20.14 | 21.33 / 19.89 / 20.52 |
| Statement | 192.80 / 193.73 / 200.61 | 212.17 / 199.62 / 214.34 |
| Full replay | 1,448.27 / 1,438.66 / 1,471.32 | 2,217.62 / 2,142.62 / 2,213.19 |
| Ordinary peak child RSS in bytes | 49,348,608 | 49,397,760 |
| Peak child RSS across phases in bytes | 771,129,344 | 822,591,488 |
| Wasm / statement / transcript in bytes | 509 / 17,673 / 31,257 | 602 / 41,495 / 48,302 |
| Cooperative debits | 4,097 | 2,049 |

RSS is the OS-reported child high-water mark. Concurrent process peaks
are not added together. The paired version pays fewer cooperative units and has a larger
path proof. This sample compares two programs on the same compiler. It
cannot establish a compiler regression or a runtime speedup.

## Findings resolved before the freeze

An independent reviewer demonstrated that reading the allocation cursor
could make a helper summary depend on caller state. Pure summaries now reject
global and heap access throughout the inlined call tree. The reviewer also
showed that comparing final fuel totals allowed a store to cross a debit.
Ordered heap events now include the number of preceding units. Both controls
were reproduced after the fixes. Additional independent tests covered fresh
programs, extra domains, stale dependencies, resealed changes, altered raw
guests, exact and one-short budgets, solver checks and proof dependencies.

The remaining trust in compiler correspondence, extraction of the path
partition and the relationship of logical sequences to guest storage is
material. The legacy family adapters reuse existing specialized proofs. They
do not make the new generic path language a complete replacement. The
current fallible parser lowering remains observational. No general source,
whole-driver, production admission or platform result is claimed. Hosted
Linux CI and remote publication are outside this local record.

## Gaps identified in the original round

* Specify final output observations and prove abstraction of private scratch
  layouts separately, retaining all frame, confidentiality and interruption
  conditions. This would let two sorting algorithms have different write
  orders while sharing the same logical postcondition.
* Prove recursive summaries over explicitly borrowed immutable slices and
  separate scalar arguments. The full search needs to retain both the key
  and all 4,096 data bytes without increasing the current input limit.
* Relate a checked executable streaming driver and its costs to the verified
  stack component, including the largest depth-16 trees. Preserve the current
  per-call limit.
* Distinguish an exclusively owned mutable component buffer from immutable
  host input. Prove caller identity, lifetime and frame preservation from
  entry without relying on an input copy.

Retain the original results. An extension for an opened task needs new,
independently committed challenges before any fresh generality claim.
M8 stays paused.
