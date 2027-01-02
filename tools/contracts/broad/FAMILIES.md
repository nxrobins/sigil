# Shared contracts for the fixed guest families

Run from the repository root in a trusted checkout with the [guest proof prerequisites](../guest/README.md) and the M1 through M4 proof toolchains. Choose an unused output directory.

```sh
python3 -ISB tools/contracts/broad/test_families.py -v
python3 -ISB tools/contracts/broad/families_replay.py var/family-run
```

The second command runs the complete legacy proof replay with two workers, including the three pilot successes and five refutations. It rebuilds the offline observers and Lean modules. Some witness groups reuse Lean module names. Each group has a separate search path. The command accepts only an output path. It refuses an existing directory and has no mode for loading saved proof objects or JSON.

The additional family proofs stay within the same 1,536 MiB Lean limit by importing only the modules needed for the closure traversal. For recursion and fallible results, five existing audit commands also import the Lean elaborator transitively. The family build runs each of those commands separately against its dependencies, then recompiles every downstream module and concrete witness. The original M3 and M4 replay stays intact. The extra build requires identical audit and witness logs, the original five witness sources, and the same seven proof records covering all 26 theorem closures and five rejected claims. A timeout, missing dependency or changed record fails the replay.

## What the proofs say

For fixed input, `Family.Exact f r x seen` means that for every pair of budgets and every candidate result, the observation holds exactly when both thresholds are met and the result is `x`. The second threshold is zero for a single budget. Some observation relations quantify over the number of model steps needed for a witness. A budget counts modeled debits or storage, never elapsed time.

[FamilyContract](FamilyContract.lean.in) proves equivalence with four checks. At the exact thresholds the right result is available. Any wrong result or deficient budget is excluded. Increasing either budget preserves an observation. Two exact profiles for one observation must agree on both thresholds and the result. Implementations with the same reference result can use different fees.

[FamilySimulation](FamilySimulation.lean.in) connects this same relation to the [general path checker](Simulation.lean.in). Given a valid edge relation and a completed modeled run, it proves the reference result, exact charge and exhaustion threshold. Two such runs with the same reference result can use different relations and prices. This bridge assumes the runs exist. The fixed families below retain their own modeled execution and completion witnesses.

| Proof group | Domain and guarantees | Required rejected claim |
| --- | --- | --- |
| [Buffers](FamilyBuffer.lean.in) | Reverse and uppercase cost `n+1`. Counting sort costs `1539+2n` and preserves each byte count in nondecreasing order. Every modeled prefix has the existing typed and AIR memory witness with bump at most 10,240. | Reverse costs only `n`. |
| [Base64](FamilyCodec.lean.in) | Block and streaming encoders implement one format. All four encoder and decoder compositions return the success tag and original bytes under their separate budgets. A funded decoder returns the error tag exactly for noncanonical input. Prefixes preserve the input frame and page limit. | A round trip returns the error tag. |
| [Expressions](FamilyExpression.lean.in) | The interpreter and compiler have independent debit thresholds. For valid expressions, modeled invocation of the compiler output gives the value rendered by the interpreter, and recovery gives the original source. Malformed inputs yield two error values. | The compiler's debit can be omitted. |
| [Mutual recursion](FamilyRecursive.lean.in) | Parity costs zero on empty input and first byte plus one otherwise. The model conserves credits at every step, rules out traps and identifies the refused frame for a short budget. | Parity always costs one extra debit. |
| [Fallible parsing](FamilyResult.lean.in) | Both module orders of the aligned experimental parser agree, including the two separate credit and allocation thresholds. The historical pre-LT-01 images cannot return the specified answer for inputs of length at least two. | The old library-first image can replace the aligned one in the agreement proof. |

All domains include empty input and extend through 4,096 bytes, except standalone Base64 decoders through 5,464 bytes. The encoder comparison additionally proves that a block encoding requires exactly `n - floor(n/3)` fewer modeled debits than streaming. Every funded streaming result is therefore obtainable with the same budget by the block encoder. This result makes no timing claim.

The two current parser captures match the historical typed rows. Their AIR, v9 and inner guest bytes differ from the historical ones. Both orders remain observations below the typed rows. The positive parser statement concerns simulations of the aligned research images only. Historical refutations stay mandatory.

## Evidence and limits

The command rechecks the pinned M3 and M4 inputs, 2,386 audited roots, 23 concrete witness modules and 41 additional pilot witness roots. Lean then checks seven new modules with 26 theorem roots at trust level zero. The dependency audit follows types and bodies across imports. Only `propext`, `Quot.sound` and `Classical.choice` are permitted axioms. Each family control changes a claim while retaining the underlying proof and must produce a Lean type mismatch. The standalone tests also check the two thresholds in both directions, wrong output, an indirect unapproved axiom, incomplete root accounting and stale workspace refusal.

After success the directory contains the usual `guest-legacy.json` and the inert `families.json`. The latter records the checker inputs, compiler and Lean identities, replay pins, closure digests, new proofs, rejected claims, and per-subject source, capture, typed, desugared, AIR, v9 and inner guest fingerprints. Projection rows use compact JSON integer arrays for hashing. Inspect the generated proofs and closure logs in `families/`. Rerun the command in another fresh directory to recheck them.

These are component proofs about ten fixed modeled guests plus historical and research comparisons. They rely on the reviewed models, observer projections, proof generators, Lean kernel, build tools and local workspace. They leave arbitrary SIGIL lowering, a universal source-to-Wasm proof, the outer wrapper, host execution, native ABI and external aliases outside this claim. The shared relation does not qualify new sources or change any linked security check, admission rule, grant, runtime limit or signing decision.
