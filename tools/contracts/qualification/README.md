# Stage C blind qualification

Two of two core challenges passed on their first verifier attempt. A separate author fixed the challenges and references before the verifier was built, then opened these two tasks against the frozen checker. Ten challenges were still sealed at the end of Stage C. This is evidence about the offline typed core only. The [guest qualification](../guest/qualification/README.md) records the later Stage D results.

Run from the repository root with the pinned Lean toolchain and ordinary release CLI built with the solver feature.

```sh
python3 -ISB tools/contracts/qualification/test_qualification.py -v
```

The test pins the binder, generator and kernel bytes from the pre-opening build, compares both positive proof reports against those pins and checks the generated theorem hashes. It checks the two original task files against the sealed manifest. Their Python reference text remains inert data. Each program and each negative variant has its own erased source and binding. Both positives used the default proof settings with no change to trusted code.

| Original task | First proof | Generated Lean statement | Independent reference check |
|---|---:|---:|---|
| C1, capped service level | 1.212 s | 1,256 bytes | The checked expression returns the minimum of 63 and the higher request for every pair in 0 through 4,096. |
| C2, seven-bit prefix | 1.080 s | 969 bytes | The fold returns the length of the longest prefix below 128 and charges one more debit than this length. |

Times measure individual local proof commands, including the ordinary compilation check. Statement sizes exclude the shared checker. Each task required one implementation, one specification and no new proof rule. The two additional developer tests in Lean connect the generated results to mathematical reference functions. These proof fragments are absent from verifier input during ordinary verification. The first separate C2 reference check failed warning-as-error on one unused simplification argument. Removing that redundant argument passed with unchanged settings and theorem. Only the standard three reviewed axioms appeared.

| Rebound negative | Distinguishing input | Expected versus faulty answer | Proof command |
|---|---|---|---:|
| C1-wrong, lower request | 4 and 12 | 12 versus 4 | Refused in 1.185 s |
| C1-edge, ceiling of 64 | 12 and 64 | 63 versus 64 | Refused in 1.156 s |
| C2-wrong, count all low bytes | 20, 255, 0 | Length 1 versus 2 | Refused in 1.071 s |
| C2-edge, include 128 | 127, 128, 129 | Length 1 versus 2 | Refused in 1.054 s |

All four controls passed ordinary compiler checks and fresh binding against the unchanged task specification. Each then failed proof. The concrete examples explain the error independently of that refusal.

The C2 runtime comparison used the ordinary grantless ephemeral path on all 85 strings up to length three over 0, 127, 128 and 255, plus three 4,096-byte boundaries. All 88 funded calls matched output and debit predictions. All 88 one-unit-short calls stopped with R801. The C1 function has a scalar interface and no tool execution claim.

The C2 proof assumes a stable initialized Public slice within the checked address and length limits. Runtime observations do not prove compilation, Wasmtime or a host implementation. Neither proof grants execution authority. These two results carry no claim about the remaining language, guest lowering or deployment.
