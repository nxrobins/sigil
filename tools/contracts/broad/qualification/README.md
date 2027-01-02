# Stage E · Independent qualification ledger

**The six-task gate remains open.** Two of the six original targets passed
directly on the first attempt. The other four have additional results with
different proof boundaries. They remain in the denominator. A green replay
checks both the accepted proofs and the recorded refusals.

The independent reviewer verified a clean checkout of
`c5484ea44b499b4a41c4c51c6e3bc5301109fca2`, then verified each of the six
Stage E hashes against the [earlier commitments](../../qualification.sha256)
before inspecting those six packets. The original JSON files in this
directory are byte copies. They contain reference text for inspection only.
No replay imports or evaluates that text. No later-stage problem was opened.
Different authors prepared the first submissions and additional components.
The trusted verifier stayed frozen throughout. No runtime, language,
allowlist, checker or security rule was changed to obtain any result.

## Original submissions

| Task | First result | Additional result on the same verifier |
| --- | --- | --- |
| [E1](E1.json) · canonical run encoding | Both two-module guests passed the same contract on 0–512 bytes. The dependency-only control invalidated the old review. | [Proofs](E1/) establish canonical runs and inverse decoding, and construct the modeled paths and prices for both guests. |
| [E2](E2.json) · stable ordering | [The first pair](E2/) has different scratch effects even on zero records. The bucket program performs another 68-byte allocation. A shared exact event trace cannot describe both. | [Stable ordering](stability/) proves insertion and revised scatter implementations through separate operational references. Both meet one mathematical stable-order relation under reviewed heap-to-list correspondence. |
| [E3](E3.json) · decimal parsing | Both two-module guests passed the same contract for all 0–16 byte inputs. | [Streaming and positional proofs](E3/) include the 65,535/65,536 boundary and a separate mathematical interpretation. |
| [E4](E4.json) · upper bound | [Both direct tools](E4/) need 4,097 input bytes at maximum. The limit is 4,096. Recursive memory reads also exceed the pure summary rule. | An iterative regression covers up to 4,095 data bytes. [Scalar kernels](upper/) support the full 4,096-element domain with an external Lean interval driver. |
| [E5](E5.json) · expression interpreter | [The full postfix input](E5/) can take 196,607 bytes at depth 16. The guest input limit rejects the domain. | [Postfix composition](postfix/) covers arbitrary trees through depth 16, using a checked stack-step guest and separate Lean token driver. |
| [E6](E6.json) · in-place rotation | [Direct writes](E6/direct/) to host input leave proof obligations unsatisfied. | [The driver](E6/) makes a separate mutable buffer, then rotates within that capacity. The frame theorem covers empty, narrow and full subranges. The initial allocation and copy remain. |

Direct first submissions supply two of four required multi-module pairs and
two of four required dual implementations with a common operational contract.
The later sorting and upper-bound components also have imported modules and
two implementations. Their distinct operational contracts or external
driver prevent counting them as unqualified direct wins. E2's initial
disagreement is a trace comparison. E4 and E5 have explicit unsupported
domains. E6 has a failed proof. None of these outcomes establishes that a
correct program is impossible.

## Effort and evidence

These are local observations from the independent authors, in seconds and
uncompressed bytes. Timings measure individual successful proof invocations
where available. They are neither benchmarks nor runtime bounds. Direct
attempts were followed by proof-data and source changes only. The later
components are follow-up evidence, never fresh blind replacements.

| Case | Generated proof bytes | Seconds | Evidence |
| --- | ---: | ---: | --- |
| E1 state machine / boundary scan | 49,567 / 42,686 | 3.169 / 2.806 | [Input layout, cost and negative examples](E1/README.md) |
| E2 original | No common operational trace | — | [Original control](E2/README.md) and [additional proofs](stability/README.md) |
| E2 insertion / fixed-bin scatter | 59,412 / 70,534 | 3.21 / 4.01 | [Separate operational proofs](stability/README.md) |
| E3 streaming / positional | 65,048 / 112,812 | 3.069 / 5.391 | [Proof and runtime observations](E3/README.md) |
| E4 restricted iterative guest | 25,297 | 2.429 | [Restricted domain](E4/README.md) |
| E4 iterative / recursive kernels | 15,117 / 18,339 | 1.567 / 1.914 | [Full-domain compositions](upper/README.md) |
| E5 stack step | 28,624 | 2.354 | [Depth, cost and refusal controls](postfix/README.md) |
| E6 direct refusal / initialized buffer | 31,026 / 56,161 | 2.024 / 3.230 | [Original and separate frame evidence](E6/README.md) |

## Reproduction

From the repository root, build the unchanged solver CLI and the
[Stage E observer](../README.md) first. Then run

```sh
python3 -ISB tools/contracts/broad/qualification/test_qualification.py -v
```

The harness checks the original manifest and [frozen file digests](freeze.json),
regenerates proofs and transcripts, tests independent candidate bindings for
incorrect and boundary variants, checks the local Lean lemmas against the
allowed axioms and runs ordinary solver-on, no-grant execution controls.
The boundary RLE negative edits only the run constructor. The harness verifies
the old caller bytes, refuses the stale review and attempts to reuse the
old transcript under the new binding. The tests also independently observe
counterexample outputs. Negative tactic results alone never disprove a
claim. Unsupported inputs and expected test refusals remain distinct from
timeouts and unexplained verifier errors, which fail the harness.

All results inherit the [conditional guest model](../README.md).
The generated path and wire proofs rely on the compiler relation, checker
translation and coverage described there. The local correspondence lemmas
are separately audited tests outside the verifier. Neither these tests nor
the sealed challenges confer execution authority or certify a host driver.
