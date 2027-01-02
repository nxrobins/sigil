# E5 · Postfix stack composition

**Component result only.** The original [monolithic attempt](../E5/)
remains in the denominator. This uses the same [E5 problem](../E5.json)
with a different interface and retains every tree through depth 16.
It makes no claim about a host, serializer, resource limits outside the
model, or an implementation that submits a whole tree in one guest call.

Run the complete check in the trusted checkout after the parent build.

```sh
python3 -ISB tools/contracts/broad/qualification/postfix/test_postfix.py
```

## Encoding

Use a stack with the top byte first. Traverse the left subtree, then the
right, then subtract. A leaf has depth zero. The largest tree has 65,536
leaves and 65,535 operators. At most 17 stack bytes are needed at any time.

| Current packet | Output | Cooperative cost |
| --- | --- | --- |
| 0, literal, remaining stack | literal, remaining stack | 1 |
| tag, right, left, tail | max(0, left − right), tail | length(tail) + 2 |

Tag 1 is an internal subtraction and tag 2 is the root subtraction. Both
take exactly the same positive path. The root distinction permits a separate
negative control. The interpreter uses a fresh immutable packet of 2 through
18 bytes per operation. A push returns its suffix. Subtraction allocates a
new stack, writes the saturated byte and copies the untouched tail. The
[contract](step.contract.json) also defines a refused stack operation with
one operand, returning an empty slice.

## Statement and checks

The frozen verifier issued a 28,624-byte Lean statement for the positive
guest in 2.354 seconds on the first CLI attempt. Its eight generated branch
cases include infeasible combinations. The test checks the statement digest
against the fresh CLI proof and the stored digest before appending the pinned
[composition proof](Composition.lean.in). Received proof files and the sealed
reference text are never run.

`Postfix.specification` includes the generated module's `Linked` and
`Accurate Branch` conclusions. For **every** tree of depth at most 16, it
constructs a `Trace` through the actual generated `Broad.Run Branch`
relation for every operation in order. Each invocation has a packet bound,
packed result, charge and modeled output stack. `copied` constructs paths
7 and 6 for the byte copy and exit. `reduce` uses paths 4 and 5 for both
subtraction cases, and `push` uses path 0. Structural induction proves
subtree results land above an unchanged stack suffix. It handles saturation
before every parent and bounds the stack by the remaining tree depth.
`drive` spends cooperative fuel one invocation at a time. For every natural
budget it yields exactly the recursively evaluated singleton stack when the
sum of charges is funded, and no result otherwise.

The emitted branch relation records packed results and charges. The explicit
byte-store list, opcode-to-input correspondence and token driver are modeled
in the local lemma. Connecting them to the captured bytes still relies on
the Stage E path extractor and manual review of these definitions against the
JSON. This proof remains separate from production checks and carries no
authority.

## Negative controls

Both incorrect guests failed the frozen verifier for path obligations with
their own binding. The [reversed operands](wrong.source) produce zero for
9 minus 3. The [late clamp](boundary.source) clamps only at tag 2. In the
byte-stack ABI an unrepresentable negative intermediate is narrowed on the
raw store, violating the proof obligation. For 5 minus (1 minus 7), the
incorrect intermediate becomes 250 and the final answer is zero instead of
five. The separate monolithic negative retains a signed temporary until the
root.

The runtime checks use fresh ordinary solver-enabled v9 certificates. They
run the four sealed examples, a mixed tree and two depth-16 skew trees. Each
intermediate stack and charge is checked over 89 funded positive invocations.
Eight more calls witness the two bad programs. Every call is also run one
debit short and must be refused. These checks exercise the ordinary runtime
without extending the scope of the theorem.
