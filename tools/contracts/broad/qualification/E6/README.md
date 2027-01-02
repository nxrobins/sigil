# E6 in-place rotation and the input boundary

Run `python3 -ISB tools/contracts/broad/qualification/E2/blocked.py E6` and `python3 -ISB tools/contracts/broad/qualification/test_qualification.py` from the repository root. The first checks the retained direct failure, independent reference lemmas and ordinary executions. The second also repeats the positive guest proof and both proof controls.

**Direct host input.** The first four input bytes encode `lo` and `hi` as unsigned 16-bit little-endian values. The remaining zero through 256 bytes hold the buffer. [Direct rotation](direct/direct.source) writes to that payload in place. Its 743-byte guest works in ordinary tests, but the frozen proof model treats host input as immutable. The full-domain direct attempt generated 31,026 Lean bytes and failed its path obligations in 2.024 seconds. That refusal remains required.

**Driver-owned buffer.** The [driver](driver.source) allocates one buffer of precisely the payload length, copies the payload, then rotates that same existing buffer. Rotation reads the first byte once, shifts each successor left, and writes the saved byte at the upper endpoint minus one. It performs no allocation or resize. The returned pointer is the original driver allocation. The readonly host bytes are preserved. This establishes a conditional result for a buffer initialized by this driver. It does not authorize mutation of a host-provided input region or prove caller alias freedom.

[The reference](rotation.contract.json) covers all lengths 4 through 260, including invalid bounds for which it leaves the initialized payload unchanged. The copy loop pays length plus one. For valid bounds, rotation pays `hi - lo`, including zero for the empty interval and one for a singleton. A rank offset of 257 places every setup continuation above any possible rotation rank. Each write has the same location, byte and preceding debit count as the reference.

The [independent developer lemma](frame.lean.in) quantifies over arbitrary memory at rotation entry. Every forward prefix leaves unread bytes unchanged. The final result therefore preserves the entire complement of the selected interval, takes the next original byte at each interior position and wraps the first byte to the last. Empty and singleton rotations are the identity. A second theorem includes initialization and proves that every returned position equals the corresponding rotated input byte, and every address outside the allocated buffer is unchanged. The lemma uses the original memory and frame definitions. Its mathematical operation and the JSON reference are linked by review. It never enters a submitted proof. The first draft needed corrections for zero-length inequalities and a simplified reflexive goal. The final check permits only the three ordinary axioms.

| Attempt | Guest bytes | Generated Lean bytes | First local result |
| --- | ---: | ---: | --- |
| Driver | 837 | 56,161 | Emitted 84,707 evidence bytes in 3.230 s, replayed in 2.818 s |
| Wrong direction | 831 | 64,608 | Refused at proof in 2.954 s |
| Extra write at hi | 871 | 61,116 | Refused at proof in 3.139 s |
| Direct input write | 743 | 31,026 | Refused at proof in 2.024 s |

The first wrong-direction source draft had a malformed local binding and failed parsing. It was corrected before the reported semantic control. Both final negative controls have independent bindings and reach the proof stage. The boundary control writes at `hi` only when that byte exists, so the error is a frame violation within capacity. The ordinary runtime checks include all four committed examples, four maximum-length cases, direct nonempty cases and the two bad results. All 15 funded runs and 15 one-short refusals matched their predictions.
