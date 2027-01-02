# Local validation for stages A through C

This historical record ends at the Stage C freeze. The [guest qualification](guest/qualification/README.md) records the later challenge openings and the original Stage D failure.

This record covers the offline core on macOS 26.7.3 arm64, 1 January 2027. The base public revision is [263d3e7d](https://github.com/nxrobins/sigil/tree/263d3e7de3592aee2fbfc3a51b894000d68116f3). Its verified tree was `29b0e5f16ea5fb4ae04e86582e5f408aaaf2dca8` with 3,959 files. The new changes are local. This is neither a release record nor a hosted CI result.

Rust 1.98.0, Z3 4.16.0, Python 3.15.2 and Lean 4.32.0-rc1 were used. The proof check requires the exact Lean revision `b4812ae53eea93439ad5dce5a5c26591c31cb697`. [Baseline pins](baseline.json) cover the original observations, security inventory, source lists, proof manifests and launcher records. The [blind replay](qualification/test_qualification.py) pins the exact three verifier files and both theorem statements. See [reproduction commands](README.md).

## A. Preserve ordinary decisions

The compiler and security owners retain all existing checks. No change to production Rust, compiler passes, Lean bridge, solver, guest ABI, runtime, policy, lockfile, grants, worker limits, approval keys or existing workflows is part of these stages. The separate read-only workflow adds gates. The only Rust changes are test selection and comparison in two test files. The public export includes the new workflow and the same proof tools and fixtures. No private review material is required.

- The versioned inventory counts 750 source, 108 AIR, 60 ABI, 184 Wasm and 133 runtime items. Eleven manual review links touch 39 items across the layers. The remaining 1,196 are explicitly unmapped. No item receives credit for a verified translation.
- All 283 legacy compiler rows remain unchanged. All 104 dedicated fixtures now also run in solver-off parity, with 45 acceptance headers, 57 refusals and two AIR shape tests. The 13 differing diagnostic pairs were restricted to rejected I013 fixtures with extra debug node detail. Each profile checks its own exact digest. No message normalization was added.
- Debug and release parity each ran four cases and left the single regeneration test ignored. The solver-off contract suite ran two tests, solver-on ran four. The self-host backend suite passed 24 tests. The ordinary policy comparison checks 284 sources in two profiles, including rejections, formal results, both module identities, capabilities, ownership, effects, entry grants and budget. All 568 observations matched. A separate build in the candidate public export repeated the comparison in 14.44 s.
- Existing regression controls recognized the incorrect line implementation on 220 of 341 short inputs. Both correct implementations passed all 341. Boundary, error, trap, non-progress and short-budget controls were retained.
- The stage A reviewer checked the original tree identity, legacy partition, solver classification, exact named test inventories and independent substitutions. The additional ledger test removes each linked item in turn and requires rejection. The crosswalk is for review only. The ordinary compiler and runtime still make all enforcement decisions.

| Security configuration | Groups | Passed | Intentionally ignored | Sum of group times | Peak child RSS |
|---|---:|---:|---:|---:|---:|
| Ordinary solver build | 8 | 324 | 1 | 59.59 s | 687.9 MiB |
| Functional capture | 8 | 324 | 1 | 76.86 s | 1,697.6 MiB |
| Functional pilot | 8 | 324 | 1 | 67.33 s | 1,685.5 MiB |

Each group was checked by exact name and status. The ignored fixture generator has no role in acceptance. Builds used local dependency caches while other proof jobs ran. Group timing includes Cargo work. The first restricted environment denied local loopback to two resource tests. All three inventories were rerun with local sockets available, without skipping tests. A concurrent build also replaced a test executable during initial setup. The ordinary comparison was repeated with a fixed solver executable. That run took 15.06 s with peak child RSS 52,346,880 bytes. Its local SHA-256 was `f1c564aef69afdc0db8d40a2848b41fedaca1596e10d07337b3e2e77d8b873c4`.

### Replay of the existing proof suites

The M0 comparison and controls ran before proof review. M1 checked 344 inputs per tool, 220 short counterexamples and 1,032 short-budget refusals. M2 checked two loop proofs and five negative witnesses. M3 checked 2,386 theorem roots and 23 witness modules. M4 checked 44 artifacts, 29 byte equalities, 12 linkage proofs and 2,752 invocations. The SpecTec comparison rejected all 211 negative controls. The combined M1 through M4 replay took 14 min 48 s with two workers.

M5 through M7 identify the exact inputs and revision in their own evidence. Keep those records separately. A provisional M6 attempt observed a changing Git revision during verification and correctly refused publication after all families ran. Only a full replay at a fixed revision and its independent inspection count. The separate service, host and actor records carry no deployment authority.

## B. Bind the reviewed claim

The specification owner chooses the expected binding independently. A public SHA-256 commitment freezes twelve independently assigned tasks before verifier construction. The other ten commitments remain sealed. The two implementations of maximum share one specification. The two byte searches share another. A change to an entry, helper, precondition, source, witness, specification revision or program invalidates the old binding.

Eight binding tests passed. These exercise ordinary compilation, unchanged executable fingerprints after erasure, malformed and oversized input, recursion, alias and write rejection, non-vacuity witnesses, stale evidence and reserved names. An independent reviewer checked helper resolution against intrinsic names and scan binding collisions. No proof-only input is placed on the ordinary compiler command line. The model allows immutable Public inputs and local scan state only. Unsupported syntax or state is refused. Owner selection and review of a meaningful specification remain essential.

## C. Establish the core property

| Obligation | Root or guard | Positive evidence | Refusal |
|---|---|---|---|
| Signed arithmetic, branches and direct calls | `safe_run`, `sound` | Two maxima, capped requests | Overflowing intermediate, false helper condition |
| Loop invariant, decrease and result | `simulate`, `scan_sound` | Byte count and two search widths | Wrong index, skipped cursor, non-progress, wrong count |
| Read-only key, bytes and packed result | `load_valid`, `keyed_loads`, `pack_inverse`, `packed_sound` | Both searches and the seven-bit prefix | Missing width or stride and a one-byte overrun even under a matching specification |
| Metering, including partial payment | `exact_fuel`, `same_result` | All budgets in the model, funded runtime calls | One unit short, expected R801 |
| Interpretation of the specifications | `search_reference`, `level_reference`, `prefix_reference` | Independent Lean statements against mathematical references | Four freshly rebound challenge variants |

The formal methods owner maintains the [core theorems](Kernel.lean). The verifier owner maintains the [bounded generator](verify.py) and [binder](contract.py). Six development proof tests covered five successful programs and eight independently bound semantic refusals. A separate developer solved both blind tasks without touching the frozen verifier. The [qualification report](qualification/README.md) includes attempts, effort and timings. A second reviewer reconstructed the statements from a clean snapshot, confirmed actual failed arithmetic obligations on the four incorrect variants and reproduced the complete 21-test suite. Runtime comparisons covered 496 search calls and 176 prefix calls, half funded and half one debit short.

Theorems concern the decoded, elaborated core. Direct calls are closed by substitution, and termination uses the finite remaining suffix. Successful reports depend on the reviewed Lean installation and kernel, with only `propext`, `Classical.choice` and `Quot.sound` permitted. The decoder, elaborator, canonical source renderer, statement generator, specification selection, compiler correspondence and local tool environment remain trusted. Slices require stable initialized memory, the documented size and base limits, and no external mutation. No theorem closes general heap reasoning, non-Public information flow, backend or native correspondence, host behavior, or the remaining production risk register.

## Measurements

The optional measurement command ran 20 samples for each implementation. Each ordinary check and call launched a fresh process. Each full verification compiled the ordinary source and started a fresh Lean process. Generation alone excludes parsing and compilation. The measured call used a 4,096-byte keyed no-match input, including the key. The table shows median and nearest-rank p95 in milliseconds.

| Implementation | Ordinary check | Ordinary call | Statement generation | Full proof | Statement size | Debits |
|---|---:|---:|---:|---:|---:|---:|
| One byte per loop | 21.04 / 33.08 | 22.59 / 24.66 | 0.228 / 0.313 | 1,116 / 1,311 | 989 bytes | 4,096 |
| Two bytes per loop | 25.30 / 55.63 | 22.86 / 26.15 | 0.212 / 0.263 | 1,113 / 1,247 | 986 bytes | 2,049 |

Peak child RSS across these samples was 674,824,192 bytes. Both canonical reports were 1,012 bytes. First proof times were 1,076 ms and 1,198 ms. No samples were discarded. The OS and build caches were warm, and unrelated proof replays ran concurrently. These are local observations. They do not establish a speedup, production regression rate or cold machine performance.

## Change control

A failed proof is inconclusive. Both a failed ordinary security check and a failed proof prevent a success report. Anonymous or stale evidence cannot change deployed behavior. The offline tool is never an authority source. For rollback, remove the additive offline workflow and companion tools together, preserving the parity and security regressions. There is no live profile or generation to revoke. Any expansion beyond this core needs separate review. M8 remains paused.
