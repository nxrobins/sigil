# R5 · Ordered saturation on a streamed tree

Run the fixed test after the [Stage E build](../../README.md).

```sh
python3 -ISB tools/contracts/broad/requalification/R5/test_r5.py -v
```

The [packet](../R5.json) matches the [precommitted hash](../../requalification.sha256).
The runner checks its hash and reads only example data from it. The embedded
Python reference is never run, quoted in a proof or used to create a fixture.

## Proof

One [SIGIL module](step.source) consumes a fresh 2–18 byte packet. A leaf
frame consists of zero and the literal, followed by the previous stack.
A reduction frame contains an operator tag, the right operand, then the
left, then the untouched suffix. The guest computes left + left − right
and clamps first below zero, then above 255, before storing its byte.
It copies the suffix into the new allocation and returns the packed window.
The [data-only contract](step.contract.json) and [review](step.review.json)
are specific to this module. Push costs one cooperative unit. Reducing
above k other values costs k + 2.

The frozen [driver](../../stream/Driver.lean.in),
[instruction groups](../../stream/Blocks.lean.in) and
[tree traversal](../../stream/Tree.lean.in) from `977f3a43` are used
byte for byte. No API, verifier or runtime change was required.

* [Path.lean.in](Path.lean.in) supplies the tree interface with the new
  integer operation, the stack ABI and paths through the newly generated
  `Broad.Branch`. Entry paths 4, 5 and 6 handle lower saturation, upper
  saturation and the interior range. Path 8 copies a byte and 7 exits.
* [Machine.lean.in](Machine.lean.in) maps the guest to the frozen executable
  instruction groups. Its encoding equals the complete newly checked Wasm
  image. It proves the reduction arithmetic, absolute addresses, output
  bytes and order of debits through the copy loop at instruction 125.
* `StreamTree.qualified` proves that incremental traversal gives the same
  left-first order as the serialized postfix representation. Every call
  receives the preceding output. No serialized tree or precomputed
  subtree value is passed to the guest. Structural induction covers every
  finite tree through depth 16. Each call has a terminating generated run.
  `StreamTree.interrupted` identifies the first unfunded packet and its
  paid prefix of private stores.
* [Final.lean.in](Final.lean.in) defines the independent recursive integer
  meaning. Finalization accepts exactly a singleton byte or a budget stop.
  `R5.final` proves that the executable interpreter returns the mathematical
  answer at the exact price whenever funded, and otherwise returns a stop
  charged at the available budget with no output.

## Controls

The [largest case](Checks.lean.in) is a full depth-16 tree with 65,536
leaves including every byte. Its two halves evaluate to 150 and 255. Its
196,607 wire bytes require 131,071 calls and 655,359 guest debits. The
runner exercises the exact and one-short budgets in separate bounded Lean
processes. It also checks every budget through one beyond the exact price
on the six examples and a skew tree, rejects depth 17, and rejects empty
and extra final values.

Fresh reviews bind both erroneous step guests to the same contract. The
[operand swap](wrong.source) yields zero for 8 and 3 instead of 13.
The [missing upper clamp](boundary.source) tries to store 400 for 200
and zero at an interior node. This violates the byte obligation. On an
ordinary raw byte store, 400 narrows to 144 and the parent then yields
156. To preserve the exact mathematical counterexample independently,
a [wide-slot runtime control](wide.source) retains 400 and applies the
upper clamp only at the root. On the specified nested tree this returns
zero instead of 45. `R5.counterexamples` also proves both distinctions
over integers. The wide-slot example is solely a counterexample.

The runner replays the positive transcript and exact guest, audits eight
Lean roots, and independently exercises ordinary no-grant v9 calls at
the exact and one-short prices. The largest runs use the checked Lean
instruction model. The ordinary host observations are smaller packet
tests. The [conditional trust and resource boundaries](../../stream/README.md)
apply, including instruction-group semantics and compiler correspondence.
No deployment or execution authority is granted.

## Local effort

One reviewed implementation, one contract and one set of loop hints
sufficed. The first positive verification passed. The path, machine and
finalization proofs also checked on their first assembled attempts. The
machine and path lemmas adapt the earlier stack proofs to the changed
registers, case split and saturated arithmetic. The first local proof
of finalization finished about two minutes after the task opened to this
author. The four local Lean fixtures total 18,113 bytes. The SIGIL source
has 26 lines. These macOS arm64 wall times measure individual successful
invocations, including startup, with no cache controls.

| Invocation | Checked bytes | Seconds |
| --- | ---: | ---: |
| Ordinary proof of the 795-byte tool | 32,742 | 2.084 |
| Composition including the unchanged traversal | 69,593 | 4.811 |
| Composition with finalization and counterexamples | 71,315 | 5.402 |
| Composition with controls and the largest funded evaluation | 73,310 | 26.590 |

The first complete run passed all three groups in 66.345 seconds.
The largest tree returned 45 when funded and stopped at 655,358 with
no output on the short budget. Both wrong step guests were refused for
unproved path obligations under their own fresh bindings. All 27 ordinary
funded packet or control runs and their 27 one-short refusals matched.
