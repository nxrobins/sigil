# Checked streaming components

Run from the repository root after the [ordinary Stage E build](../README.md).

```sh
python3 -ISB tools/contracts/broad/stream/test_stream.py -v
```

This local developer test binds the [original E5 task](../qualification/E5.json)
to the [reviewed stack guest](../qualification/postfix/step.source) and an
executable Lean driver. It uses the existing verifier, guest and limits.
The original [whole-input refusal](../qualification/E5/) remains valid.
No guest receives a whole tree.

## Reuse after the freeze

[Driver.lean.in](Driver.lean.in) depends only on the Broad simulation
definitions. It works independently of the instruction groups below, the
postfix fixture and any particular tool. The public API is for trusted
developers writing new fixed tests. There is no loader for received Lean,
callbacks or guest code. Keep the ordinary source, contract, hints and review
as inert inputs to [prove.py](../prove.py). Never feed packet text, including
a reference program, to the proof checker.

1. Rebuild and check the tool with the frozen verifier. Verify that the
   freshly emitted statement digest matches both the proof report and the
   reviewed pin. Append the local driver definitions and the new reviewed
   developer fixture to this statement in a separate test. Pin test files,
   verify all root axioms and retain the usual limits. The
   [runner](test_stream.py) shows the procedure.
2. Define a closed typed operation, `encode : Op → Flow.Packet` and
   `kernel : Flow.Kernel`. A packet is a list of bytes. One call consumes
   `encode op ++ state` and produces an optional reply containing the packed
   word, output bytes and total cooperative cost. A missing reply or input
   over 4,096 bytes is invalid. Enforce narrower ABI domains in the kernel
   and prove them for all reachable states.
3. Define the guest-specific `effects : Flow.Packet → Flow.Reply → Prop`.
   Prove the output window and contents, memory effects, ordering and cost
   for the **same** packet, including the meaning of a partially paid
   invocation. Link the executable model to the exact captured bytes.
   `Flow.Call kernel Broad.Branch effects input answer` requires a kernel
   result, transport bound, effect proof and a generated `Broad.Run` at
   the returned word and price. A path by itself only constrains the
   packed word and charge. The effect relation and its proof are essential.
4. Use `Flow.Trace.done`, `.step` and `Flow.concat` to prove
   `Flow.Trace encode kernel Broad.Branch effects ops initial final cost`
   over the full intended domain. `Flow.correct` then gives the precise
   result of `Flow.drive encode kernel ops initial budget`. Each complete
   call hands only its output to its successor. Any shortage returns
   `.stopped budget` with no output. `Flow.interrupted` locates the first
   underfunded packet and proves the prefix trace and remaining payment.
5. A producer may feed one operation or chunk at a time with
   `Flow.advance encode kernel chunk budget prior`. Start with
   `.complete 0 initial`, keep the same total budget and thread each result.
   `Flow.fuse` proves chunk boundaries preserve order, payments and stopping.
   Prove that the producer is equivalent to the abstract sequence. See
   `StreamTree.incremental`, `qualified` and `interrupted` in
   [Tree.lean.in](Tree.lean.in).

The optional [Blocks](Blocks.lean.in) model pairs executable instruction
groups with their encodings. It supports an unsigned byte load helper at
index 8, entry 9, signed-safe integer arithmetic, six comparisons,
nonnegative constants 0–255, conditional constant assignment, early exits
and a bounded final loop. Locals have one-byte indices. Each instruction
group records its actual register operands. Reads must be from immutable
input at 1,024. An out-of-window load invalidates the invocation. Output is
an unchanged input window or a fully initialized contiguous fresh allocation.
Each recovered store must have the next address, a byte value and a preceding
payment. The loop iteration bound is separate from the guest fuel budget.
This subset relies on the ordinary verifier for machine widths, typing,
control flow and safety. For another instruction layout supply its own
fixed checked model using the independent driver API.

## E5 evidence

[Machine.lean.in](Machine.lean.in) defines the step from instruction groups.
`exactGuest` checks the **entire** encoded module against `Broad.image` in
the kernel. `Broad.Linked` in turn ties it to the fresh guest bytes and
export. The executable model reads the real packet, evaluates the selected
branch, updates the allocation cursor, records absolute store addresses and
debit positions, and unpacks the return. The copy-loop induction proves
that each byte is read from its corresponding input position and written to
the next output position. The driver obtains its state from this receipt.
The [original path proof](../qualification/postfix/Composition.lean.in)
provides the matching branch runs.

`StreamTree.execute` accepts a typed finite tree and a natural budget. The
wire specification emits `[0, literal]` or left subtree, right subtree,
then `[1]`. A terminal operator gets tag 2 when framed for the step guest.
A separate round-trip theorem proves this order for every tree and arbitrary
suffix. Traversal issues one frame at a time without materializing the full
wire or token list. The depth check reads the tree before issuing any calls.
Leaves cost one unit. A subtraction with k pending values below its operands
costs k + 2, including the final loop check.

For **all** trees through depth 16, `qualified` proves the exact recursive
answer with saturation at each node, or a stop at the supplied budget.
Every packet is 2–18 bytes and each output at most 17 bytes. The maxima
are 196,607 wire bytes, 131,071 calls and 655,359 cooperative guest units.
`interrupted` identifies the exact paid prefix of scratch stores inside the
interrupted call. No scratch byte or partial answer is returned on failure.

[Checks.lean.in](Checks.lean.in) exercises a full depth-16 tree with varying
leaves at exact and one-short budgets, all shortages on smaller examples and
a depth-16 skew tree, plus invalid depth, framing, addresses, stores and
packet sizes. The Python harness also checks the two original wrong guests
and independent ordinary solver-enabled, no-grant host packets, including
every short budget of a maximum-width reduction.

## Claim boundary

These are offline conditional component proofs and fixed local executions.
The largest runs execute Lean's instruction model. Ordinary runtime checks
are packet samples. The instruction groups, their correspondence to Wasm
semantics and the [existing Stage E trust assumptions](../README.md) remain
material. The pure model computes a receipt for a single packet before
applying the meter. The recorded debit positions characterize the visible
prefix on interruption. Cooperative cost excludes Lean evaluation, tree
construction, host memory, wall time and transport. No execution authority,
platform claim, admission change or M8 work follows.
