# E3 · Canonical decimal to optional unsigned 16-bit integer

An independent author opened [E3](../E3.json) after the `c5484ea4` freeze and
verified SHA-256 `8b3836c58691c5286f992a02b677c9bb98c05febc43f8aab5599073db26a1a23`
against the original commitment. The reference text stays inert. Both
implementations cover every input of 0 through 16 bytes under the same
[contract](decimal.contract.json). Both import the classifier from the
separate `ascii` module. No trusted changes were requested or needed.

An empty output denotes None. Exactly two bytes in little-endian order denote
Some(value), so the value zero and failure are distinct. Input remains
immutable. Successful calls allocate two bytes after the input. The classifier
maps ASCII digits to their numeric values and every other byte to sentinel 10.

The contract rejects the empty string, inputs longer than five bytes and
redundant leading zeros before entering the loop. At each head,
`5 - i` bytes remain and `v` is the numeric value of the prefix. Its
bound `v < 10^i` is expressed by six linear implications. This permits
five-digit intermediate values greater than 65,535 and forces `v = 0` at
position zero. The final range check precedes allocation and conversion.
Each loop test costs one debit and each classifier call one more. A bad
byte at one-based position k costs 2k. A full scan of n bytes costs 2n+1,
including the terminal test. Initial rejection requires zero debits.

[Streaming](stream.source) updates the accumulator as `10*v + digit`.
[Positional](weighted.source) adds each digit multiplied by its absolute
decimal place weight. Register 16 holds `10^(5-i) * v` at each cut. At
position zero the hints use v itself because both are provably zero.
At the last head the weight is one. Both use the ordinary packed guest ABI.

[Decimal.specification](Reference.lean.in) independently proves the
list-level reference against nonempty ASCII decimal syntax, absence of
redundant leading zeros and the mathematical base-ten fold bounded by 65,535.
Its growth lemma justifies early rejection of all longer strings. It also
proves the success bytes recover that fold and the high byte fits. The
correspondence of this list presentation to the JSON is reviewed manually.
The frozen checker separately proves the modeled path conditions, charges,
heap events and guest framing, with the parent checker's documented trusted
correspondence assumptions.

| Source | First CLI outcome | Paths | Generated Lean bytes | Seconds |
| --- | --- | ---: | ---: | ---: |
| stream | Passed | 24 | 65,048 | 3.069 |
| weighted | Passed | 28 | 112,812 | 5.391 |
| wrong | Unproved path obligations | — | — | 3.337 |
| boundary | Unproved path obligations | — | — | 3.855 |

The positive sources, data and first Lean checks took about one minute
after opening, followed by the ordinary execution and independent reference
checks. Timings are single local measurements. Both negative subjects used
the streaming hints with freshly proposed reviews. [Wrong](wrong.source)
accepts `00` and [boundary](boundary.source) accepts `65536` by wrapping.
Each produces Some(0) where None is required. The ordinary runtime checks
corroborate both counterexamples. They also cover the six frozen vectors
against an independent oracle, 67 distinct inputs per positive source,
122 one-short refusals on those programs, and two one-short refusals on the
bad variants. No grants are supplied.

From the repository root after the parent build, run

```sh
d=tools/contracts/broad
e="$d/qualification/E3"
for name in stream weighted
do
  python3 -ISB "$d/prove.py" "$e/$name.source" "$e/decimal.contract.json" \
    "$e/$name.hints.json" "$e/$name.review.json" --entry tool__tool_main
done
(cd proofs/lean && lean --stdin -t0 -j1 -M1536 -DmaxHeartbeats=800000 -DwarningAsError=true) < "$e/Reference.lean.in"
python3 -ISB "$e/test_runtime.py"
```
