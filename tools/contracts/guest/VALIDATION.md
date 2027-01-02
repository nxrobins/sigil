# Stage D local validation

This record covers the general correctness branch on macOS 26.7.3 arm64 using Rust 1.98.0, Python 3.15.2, Z3 4.16.0 and Lean 4.32.0-rc1. The baseline is the A–C implementation at `a8bcca21`. The final checker freeze is `324c5d9e`. The combined proof tests are at `38e98c89`. The [replay guide](README.md) gives the commands. No external publication or deployment is part of this result.

## Decision and population

The finite offline guest gate passed under the plan's replacement rule. Both earlier core tasks carried through to the exact emitted guest. One of the two newly opened D challenges passed blind. The other required a generic capability and is retained as a regression. The [curator's record](qualification/README.md) describes all attempts, controls and timings.

1. Freeze `42d5a16a` could represent only a fixed-base slice. It refused D1 before proof, even though an ordinary implementation worked. The original D1 proposals, bindings and runtime witnesses are retained. They earn no blind credit.
2. The independent curator committed the replacement digest at `3f34f6fa` before development resumed. The revised checker at `324c5d9e` adds bounded cuts for either side of a slice, including keyed and paired forms. Three other suffix implementations were proved. There is no branch in the checker for any named challenge. The Stage C kernel, emitter, binder and qualification pins are unchanged.
3. The curator verified the replacement commitment after the second freeze. D2 passed on its first guest attempt. D1 counts only as a regression. The other nine original challenges stay sealed. This establishes no broad language coverage.

| Task | Guest bytes | Lean bytes | Combined result for all cooperative budgets |
|---|---:|---:|---|
| C1 | 437 | 40,107 | [Capped maximum](qualification/C1.guest.lean.in) with one direct-call debit |
| C2 | 516 | 37,200 | [Seven-bit prefix](qualification/C2.guest.lean.in) with one more debit than the prefix length |
| D1 regression | 551 | 37,395 | [Drop leading zeroes](qualification/D1.guest.lean.in) with one more debit than the number dropped |
| D2 fresh | 610 | 37,812 | [Longest affordable prefix](qualification/D2.guest.lean.in) with one more debit than the prefix length |

Lean byte counts are for the generated checker input before adding the separate reference and composition tests. The [qualification test](qualification/test_blind.py) pins all eleven trusted source hashes and the four generated theorem hashes. Each positive has a fresh emission, full replay, independent reference, composed execution theorem and axiom audit. Explicit guest-file replay also matched all four binaries. Each of eight wrong variants passed ordinary validation, source binding and statement generation before proof refused it. The independent D runtime comparison covered 542 funded and 542 one-short calls across original, revised and negative subjects, including 264 pairs for D2. The C suites separately ran 496 search and 176 seven-bit prefix calls.

## Checks and responsibilities

| Owner and boundary | Positive check | Required refusal |
|---|---|---|
| Frontend and security | Single source and entry, pre-desugaring security input, exact typed projection, linked v9 verdict | Changed resolution, visibility, label, branch, source, checker or CSIR |
| Compiler and AIR | Reconstructed A0, unchanged A1 memory graph, exact A2 and budget | Changed operands, byte offset, control edge, missing or misplaced charge |
| Backend | Feature-limited Wasm validation, complete binary match, callee links, Lean `exact_code` | Wrong imports, export, body, memory, profile, outer ring, duplicated or truncated sections |
| Formal methods | `guest`, `loop_sound`, `slice_sound`, `scalar_meter` and four independent compositions | Wrong predicate or address even if both AIR and Wasm agree on the wrong behavior |
| Evidence and host | Recompile and reprove, explicit byte match, unchanged ordinary observations | Changed theorem with valid checksum, grant, unsupported host or engine, one-short budget |

All six frontend and seven guest test groups passed. Every one of 3,721 one-bit changes, one per byte across the seven original guest modules, was refused. Separate tests changed semantic fields and recomputed transport hashes. The ordinary compiler and source comparisons are independent of the byte round-trip. The guest theorem uses the full binary as a literal and checks its encoding by kernel reduction. Each proof runs at trust zero with the existing limits and axiom allowlist.

An independent reviewer caught a static overcharge for calls in skipped Boolean operands before the first freeze. The cost now depends on whether the operand executes. Both short-circuit operators have proof regressions. Calls within scans require extra fuel outside this model and are refused. Independent checks included nested and unused arguments, mismatched callees, a matching A2 and Wasm edit to the second paired load, a suffix with the right length and wrong address, and a prefix stopping immediately when the allowance reached zero. These checks exercised the appropriate semantic obligation. The reviewer reproduced all seven qualification groups at `38e98c89` from a clean archive with separately supplied compiler binaries in 94.12 seconds. All eight rebound controls failed arithmetic obligations. Six also failed guest execution obligations. No refusal depended on a timeout or missing dependency.

## Existing guarantees

The security reviewer compared authorization, disclosure, feature sets, limits and ordinary test identities. The new tools have no runtime consumer. The workflow only appends checks under read-only permissions. Production Rust, dependency manifests, the lockfile, all pre-existing proof roots, worker limits, compiler flags for ordinary operation, admission and release rules are unchanged. No security check can be discharged by this evidence.

* All 324 required tests and the one intentional fixture-generator ignore matched by name and status in each ordinary, capture and pilot configuration. Every profile matched 568 recorded observations and 1,235 inventory entries. All 24 self-host parity tests passed.
* Debug and release parity retained 283 baseline rows and 104 solver rows, with the same 13 diagnostic pairs. Both solver-off tests and all four solver corpus tests passed. The 14 functional and 24 endpoint controls passed. The release validator refused all 132 planted cases and the pending template still blocks release.
* The unchanged pilot replay and the separate adapter both ran. M1 covered 344 inputs per tool, 220 short counterexamples and 1,032 short-budget refusals. M2 checked the two loop proofs and five negative witnesses. M3 checked 2,386 theorem roots and 23 witness modules. M4 verified 44 artifacts, 29 byte equalities, 12 linkage proofs and 2,752 invocations. The adapter took 10 min 32 s and bound all eight subjects, including two diagnostic-only controls. The separate SpecTec comparison passed 211 controls.
* The dependency audit with registry and advisory refresh passed with warnings denied. All 15 workflow files parsed. The 24 hygiene tests and 18 export, preservation and pin tests passed.

## Local public export

The exporter reproduced the frozen checker and the combined qualification revision byte for byte. The public build reused local dependency caches and rebuilt the SIGIL crates. Its ordinary CLI matched all 568 observations. All eight security groups in each of three configurations matched the same 324 required passes and single intentional ignore. Together the two trees account for 48 checked groups. The exported observer reproduced all eight legacy subjects against the private replay's checked proof outputs. The full M1–M4 proof run was performed in the private tree.

The public A–C binding, proof, runtime and independent qualification tests passed. The final public replay used the binaries rebuilt from the identical exported compiler and observer sources. It passed all six frontend, seven guest and seven combined qualification groups. No private fixture or new credential is needed to run the guest tests. This was a local export rehearsal. There was no change to the public repository or sync pin.

## Performance

The [benchmark](benchmark.py) used the original 4,096-byte keyed no-match workload and 20 fresh proof replays per search, with local build and filesystem caches warm. Entries show median and nearest-rank p95 in milliseconds. Other builds and proofs were active. Each replay starts a separate Lean process. Statement generation alone uses the decoded images.

| Width | Ordinary check | Funded invocation | Generate | Full replay | Initial emission | Evidence bytes |
|---|---:|---:|---:|---:|---:|---:|
| One | 20.67 / 50.19 | 22.98 / 30.10 | 0.59 / 0.73 | 3,662 / 3,879 | 3,701 | 46,390 |
| Two | 21.21 / 26.33 | 23.23 / 24.89 | 0.61 / 0.70 | 4,035 / 4,221 | 3,837 | 68,663 |

Peak child RSS was 869,384,192 bytes for the benchmark including Lean. The ordinary baseline alone used 52,576,256 bytes versus 52,346,880 previously. The one-byte workload's first p95 comparison exceeded the 5% review trigger. The saved A–C CLI and current ordinary executable were byte-identical. Three follow-up rounds per fixture alternated the two paths, with 50 checks and 50 invocations per binary per round. The largest observed p95 increase was 4.1%. There was no repeatable increase over the trigger. All measured outputs and charges matched. Cold machine performance and hosted timings remain unmeasured.

## Limits and rollback

The observation and projection code, elaboration and theorem construction, model of instruction groups and cooperative host, specification review, toolchain and kernel remain trusted. The scope is the documented pure Public subset with stable input memory. It does not close general compiler, heap, information-flow or engine correspondence risks. There is no grant, release, operator or production approval. Hosted Linux, full workspace CI and fresh M5–M7 operational replays are outside this local validation. M8 stays paused.

For rollback, remove the Stage D workflow additions, offline guest tools and their documentation together. Preserve the A–C baseline and the ordinary and fixed-pilot checks. There is no new live generation to revoke. Keep any later use of these offline records separate from signed operational evidence.
