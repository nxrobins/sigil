# Two lowercase hex encoders, one reference

Run in a trusted checkout after [building the solver CLI and observer](../PACKAGES.md) and installing the pinned Lean toolchain.

```sh
python3 -ISB tools/contracts/broad/codec/test_codec.py -v
d=tools/contracts/broad/codec
for name in branch inline
do
  python3 -ISB tools/contracts/broad/prove.py "$d/$name.source" "$d/hex.contract.json" \
    "$d/$name.hints.json" "$d/$name.review.json" --entry tool__tool_main
done
```

[The shared contract](hex.contract.json) covers 0 through 4,096 public input bytes. It reserves `2*n+1` bytes after the input and returns exactly `2*n` bytes. Each byte becomes two lowercase ASCII hex digits, high nibble first. For example, the bytes `00 9a ff` give `009aff`. The spare byte stays outside the returned slice. Each loop iteration advances `i` by one and reduces the remaining length `n-i`.

| Implementation | Digit conversion | Modeled cooperative fuel |
| --- | --- | --- |
| [Branch](branch.source) | Calls the imported helper twice per byte, adding 48 or 87 | `3*n+1` |
| [Inline](inline.source) | Computes `x + 48 + 39 * ((x + 6) / 16)` with integer division on a nibble | `n+1` |

Both charge one unit per loop test including the final test. The digit fee in each hints file is charged before its corresponding store. Removing both calls saves two modeled units per input byte. No elapsed-time or constant-time claim follows.

The tests compare both reviewed proofs, check the reference against all 256 single-byte hex encodings and exercise stale review rejection. Fresh proposals test an incorrect digit, an extra output byte only at either endpoint, an input bound of 4,097 and a charge moved across a write without changing its total. These offline proofs are conditional on the checked guest model and trusted translation. They grant no execution authority.
