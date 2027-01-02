# Independent guest qualification

## Original challenge, D1

**First attempt failed.** The first frozen guest verifier could return only a prefix or a scalar. The independently committed tool must drop leading zeroes and return the remaining suffix, preserving embedded and trailing zeroes. A variable start address is essential. A key byte cannot encode an arbitrary offset. The original challenge still counts as a missed blind task. Its later success is regression evidence only.

The original proposals are retained in `original/`. At the time no suffix grammar existed. These drafts used suffix length as the fold result. The two review files are the proposed source, program and specification fingerprints and were never accepted bindings. Original D1 rendering, proposal, inspection and emission each refused with `slice interface` in 0.045, 0.042, 0.075 and 0.078 seconds respectively. Its boundary mutant met the same four refusals. No evidence existed to replay. The unchanged ordinary solver-enabled compiler and grantless host nevertheless ran the hand-written tool successfully.

The 46 runtime cases include every string through length three over 0, 1 and 255, all four committed examples, and two additional length-4,096 inputs, retaining duplicates. All 46 calls matched the original specification, and all 46 one-unit-short calls exhausted fuel. The ordinary all-zero-removal mutant disagreed on 15 inputs. It allocates a fresh output and lies outside the read-only verification profile. Consuming the first nonzero byte disagreed on 39 inputs.

**After the generic extension.** A bounded cut now supports either side of an immutable slice. The reviewed specification returns the number of leading zeroes, using the full length for the all-zero case. The generated implementation tests whether the byte is positive and returns the cut index. The independent Lean proof connects this to `List.dropWhile` and proves that the debit count is the cut plus one, hence at most input length plus one. The implementation preserves all bytes following the cut. The separately reviewed proof initially needed a local list-length induction and removal of an unrelated hypothesis from that induction. The final replay used the ordinary lint, heartbeat, timeout, trust and axiom settings.

Evidence emission took 3.262 seconds and replay 3.360 seconds on the first successful regression run. All 46 funded and 46 short ordinary calls matched again. Both fresh cut controls passed the complete frontend, security and guest statement checks and failed proof. `D1-count` uses total zero count as the cut, which incorrectly drops data on inputs such as [9, 0]. `D1-edge` advances beyond the first nonzero. Their proof refusals took 3.190 and 3.397 seconds. The original allocating control remains a separate runtime test.

## Replacement challenge, D2

**First blind attempt after the new freeze passed.** A separate challenge was committed by digest before the slice extension. The independent author verified that digest after the new freeze, then opened the packet. No trusted edit was requested or needed. The nine later challenges remain sealed.

The first input byte sets an allowance. Return the longest initial payload prefix whose unsigned byte sum fits. The implementation compares each next byte with the remaining allowance. The contract instead compares the accumulated sum including the next byte with the fixed original allowance. The `bytes` invariant suffices because every accepted running sum stays between zero and the one-byte allowance. With a group width of one, the answer costs the selected length plus one cooperative debit. The number of raw input bytes is therefore always sufficient.

The independent Lean reference theorem quantifies over every candidate prefix length. It proves that the chosen prefix fits, is maximal even when zeroes follow an exact fit, and has the required debit count. Two drafts of this additional developer lemma needed corrections to simplify integer casts and the induction hypothesis. The ordinary guest verification had already passed. Only the final theorem is used in the replay, with the same limits and no new axiom.

| Recorded first run | Original D1 after extension | Fresh D2 |
|---|---:|---:|
| Guest bytes | 551 | 610 |
| Generated Lean bytes | 37,395 | 37,812 |
| Evidence emission | 3.262 s | 4.155 s |
| Evidence replay | 3.360 s | 3.785 s |

Both D2 negative variants have independently regenerated source and review bindings against the original task specification. Both reached statement generation through ordinary security validation, then failed proof. The wrong implementation admits each byte in isolation and incorrectly returns both payload bytes for [3, 2, 2]. The boundary implementation rejects an exact fit and incorrectly returns only the first for [3, 1, 2]. Their proof attempts took 4.230 and 3.828 seconds respectively. These examples explain why each result violates the requirement.

The funded and one-unit-short ordinary runtime tests cover 264 D2 cases, with repetitions retained. The suite includes 255 short inputs, seven committed examples, and two further maximum-length boundaries. Both negative witnesses are also executed with their own fresh ordinary certificates. The positive D2 calls matched the required bytes and charges. All one-short calls failed with R801.

## Replay and limitations

From the repository root, build both binaries as described in the [guest instructions](../README.md), then run

```sh
python3 -ISB tools/contracts/guest/qualification/test_blind.py -v
```

The replay checks both Stage D commitments, all eleven frozen checker files, the four guest theorem digests, fresh evidence, the reviewed reference lemmas, eight independently bound guest controls and ordinary execution. The [Stage C suite](../../qualification/README.md) separately checks both earlier commitments. The independent reference lemmas are local test code, separate from the guest verifier. The sealed Python reference text is never run by the tests. Timings describe single local attempts. No result grants access, validates a production runtime or extends the read-only Public guest profile to arbitrary code.
