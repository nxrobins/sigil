# Stage E · General SIGIL components

The engineering goal is to prove more ordinary SIGIL programs against reusable
data-only references while preserving the existing security model. M8 is paused.
This early implementation has **no admission or execution authority**. Neither a
file produced here nor a passing exit code satisfies any deployment check.

The current goal is [Stage E requalification](requalification/README.md).
The [original ledger](qualification/README.md) retains its two direct
passes out of six. The new work covers [logical outputs](observation/README.md),
[borrowed and owned slices](component/README.md) and
[executable streams](stream/README.md). See the [codec pair](codec/README.md)
for two independently metered implementations of a single reference.

## Try a proof

Use the trusted checkout, pinned Lean, ordinary release CLI, locked Cargo
dependencies and solver-on Z3 environment in the parent workflow.

```sh
cargo build --release --locked -p sigil --bin sigil --features solver
d=tools/contracts/broad
python3 -ISB "$d/build.py"
x="$d/examples"
python3 -ISB "$d/prove.py" "$x/paired.source" --entry tool__tool_main --inspect
python3 -ISB "$d/prove.py" "$x/paired.source" "$x/reverse.contract.json" "$x/paired.hints.json" --entry tool__tool_main --propose
python3 -ISB "$d/prove.py" "$x/paired.source" "$x/reverse.contract.json" "$x/paired.hints.json" "$x/paired.review.json" --entry tool__tool_main
python3 -ISB "$d/prove.py" "$d/packages/specialized.json" "$x/prefix.contract.json" "$x/specialized.hints.json" "$x/specialized.review.json" --entry tool__tool_main --package
```

Read the SIGIL program, reference, domain, prices and proof hints. Check the
proposed binding against the intended inputs before saving it separately. The
review binds canonical contract and hints, exact source, entry, guest bytes and
canonical locked package if applicable. A proposal is unsigned. It cannot
establish user intent. The caller must control the reviewed files.

* `--inspect` lists zero-based instruction positions, the exact module and
  selected export index. `--propose` prints a candidate review.
  `--statement` requires the review and shows the generated Lean source.
  These are inspection modes with no proof verdict.
* Default verification requires a fresh ordinary check and a fresh proof.
  `--emit` returns a canonical local transcript on stdout. With
  `--evidence FILE`, the verifier repeats the complete process and compares
  **every byte** of that transcript. Pass `--wasm FILE` to also compare a
  particular guest. This never launches Wasm. No received Lean or certificate
  is interpreted as a proof. Proof failures, unknowns, timeout, unsupported
  input and invalid evidence all exit unsuccessfully. A failed tactic is
  inconclusive unless an independent counterexample establishes a false claim.

## What is established

1. [Capture](CAPTURE.md) compares two ordinary compilations and replays
   desugaring, lowering, memory, cooperative fuel and emission. It rechecks
   the original v9 security obligation. The independent solver-enabled CLI
   must also emit identical bytes. [Package checks](PACKAGES.md) additionally
   bind resolution, interfaces, dependency closure and each instantiation.
2. The validator decodes the whole module. Python reconstructs its sections,
   instructions and immediates. Lean independently frames the module from
   signatures, locals, encoded instruction groups, exports and data. It checks
   every byte and the selected export by kernel reduction. The copy of the
   fixed host framing is intentional. There is no startup code or outer ring.
3. Python symbolically executes the decoded integer instructions, resolves
   direct and constant-table indirect calls, and generates universal
   obligations over all inputs in the declared intervals, byte values and
   arbitrary unbound locals. No user spelling enters a Lean identifier.
   The kernel proves each generated obligation, including unreachable traps,
   actual register bindings and the rank decrease at recursive edges and
   loop cuts. A helper summary has a separate body proof. Mutable globals,
   heap operations and memory reads are forbidden throughout its call tree.
4. [Simulation](Simulation.lean.in) proves equal terminal results and unit
   debit totals for all linked modeled paths and hence equal metering outcomes
   for every natural budget. Strict rank descent bounds continuations. Given
   a total transition system on invariant states with the stated coverage and
   rank links, every start has a terminating play following its successors.
   For packed tools the path conditions compare each ordered heap mutation
   and its preceding debit count. Scalar claims hide internal scratch effects.
   [Existing family proofs](FAMILIES.md) independently instantiate the same
   exact-result and budget relation using the original, stronger family
   semantics. Those adapters retain their specific hypotheses and witnesses.
5. Replay uses the pinned Lean revision, the ordinary 45-second proof deadline,
   1,536 MiB Lean setting, 800,000 heartbeat setting and warnings as errors.
   Only `propext`, `Classical.choice` and `Quot.sound` are permitted.
   Rendering has a separate 30-second wall and 20-second CPU ceiling,
   bounded work and a 256 KiB statement limit. Linux also caps address space.
   macOS checks resident usage during symbolic exploration. This is local
   developer tooling, without a hostile-process isolation guarantee.

**Conditional claim.** Compiler passes are replayed using production routines.
Their semantics, source correspondence, the observer, decoding, path
partition, coverage and completeness of the generated conditions and the
reference elaborator remain trusted. The abstract transition-system instance
for an arbitrary guest is not constructed in Lean. In particular, the byte
equality theorem alone cannot establish the correctness of instruction
semantics. The Lean theorem is about the generated modeled paths. No result
here validates a frontend for another language, arbitrary source equivalence,
a live runtime, machine stack, host driver, wall time, native code or a platform.
The [narrower guest verifier](../guest/README.md) still requires its independent
source and pass reconstruction wherever it applies.

## Reference and proof data, version 1

See [one shared reference](examples/reverse.contract.json) and the
[one-byte](examples/reverse.hints.json) and [paired](examples/paired.hints.json)
proofs. JSON is ASCII with unique keys, at most 65,536 bytes, 1,024 structural
nodes and depth 24 for a contract or hints document. No floats, booleans,
paths, extension hooks or proof terms occur in this grammar.

* A contract has `version`, positive `revision`, `abi`, `params`, `body`
  and a `states` object. Scalar parameters are one to eight distinct
  `[name,lo,hi]` signed 64-bit closed intervals in argument order. The tool
  ABI requires the exact export `tool__tool_main` and one interval for `n`
  within 0 through 4,096. The input starts at `p`, the observed initial bump
  pointer. It may include zero bytes. Empty input is allowed.
* An expression is an integer, a variable or a prefix array. Binary operations
  include `+`, `-`, multiplication by a constant, `min`, `max` and division
  or remainder (`/`, `%`) of a nonnegative value by a positive constant.
  `["if",predicate,x,y]` selects a value. `["byte",i]` reads input byte i.
  `["load",address]` reads an in-bounds byte. Predicates use comparisons
  `== != < <= > >=`, `not`, `and` and `or`.
* Statements use prefix arrays too. `let name value rest` binds without
  shadowing. `alloc name size rest` extends the bump arena. `store addr byte
  rest` writes a byte. `charge amount rest` accounts for cooperative work.
  Only that amount may be a `["fee",name]` from the implementation's reviewed
  `fees` map. Fees cannot influence control or results. `if predicate yes no`
  splits paths. `return value` ends a scalar call. `slice address length`
  returns a packed window, including the distinguished empty pair (0,0).
  `next state [values...]` transfers to a named state.
* Each state has additional parameter names in `params`, a predicate
  `invariant`, nonnegative decreasing `rank`, an ordered list of live
  allocation sizes in `areas` and a `body`. Original arguments are immutable.
  Hints contain `version`, `heads`, `summaries` and optional `fees`. A head
  identifies a `state`, the entry function's `loop` instruction index `pc`,
  `locals` pairs of register number and expression, and `steps` from 1 to 8
  or conditionals choosing those counts. A stronger per-head `invariant` is
  optional. All such bindings must be established on entry and preserved
  when control returns. A pure recursive summary gives a function `index`,
  interval `params` and expressions for `rank`, `value` and `cost`.
  Every recursive call must prove preconditions and descent, including calls
  through an inlined helper. Inputs cannot supply axioms.

## Memory, arithmetic and exclusions

The tool model starts with one private 64 KiB page, disjoint static data and
an immutable input. Allocation must remain within that page. Reads require a
live window. Writes must lie wholly in one fresh allocation. The checker
requires signed word and byte ranges, checks effective addresses, rejects
partial read overlaps and uninitialized word loads, and treats unforwarded
bytes as arbitrary. Matching a freshly written word requires identical address
and width. Reclamation is stack-shaped. Reallocation after release and loop
cuts through release are excluded. This is address-range provenance in a
private guest with exclusive scratch ownership. It does not implement a
source-language pointer identity calculus or prove external alias freedom.

All mathematical intermediate results at checked arithmetic sites must fit
their signed machine widths. Some valid wrapping, negative division, bitwise
or zero-extension cases are conservatively refused. Dynamic dispatch without
a resolved slot, dynamic growth, arbitrary layouts, general nested loop cuts,
unrestricted higher-order effects, security releases, actors, foreign code,
floating point, secret data and external grants are outside this route.
Existing security labels and entry checks are retained, including the tool
result's Internal boundary. Nothing here proves constant-time execution.

## Evidence and rollback

```sh
python3 -ISB tools/contracts/broad/build.py --test
python3 -ISB tools/contracts/broad/test_capture.py
python3 -ISB tools/contracts/broad/test_packages.py
python3 -ISB tools/contracts/broad/test_families.py
python3 -ISB tools/contracts/broad/test_broad.py
python3 -ISB tools/contracts/broad/codec/test_codec.py
python3 -ISB tools/contracts/broad/inventory.py
python3 -ISB tools/contracts/broad/qualification/test_qualification.py -v
python3 -ISB tools/contracts/broad/families_replay.py var/broad-replay
```

See the [local verification record](VALIDATION.md) for the two independent
reviews, the security comparison and the remaining obligations. Optionally
run `python3 -ISB tools/contracts/broad/measure.py` for 20 fresh-process
samples of ordinary checking, one 4,096-byte guest invocation, statement
generation and full replay per reversal implementation. Each measurement
checks its results. The report covers first invocation, median, p95 and
child-process memory. It does not control the operating system page cache
or hardware scheduling.

The inventory reproves 13 inputs under five contracts, including two package
documents. Four contracts have distinct guest implementations. It emits
one TSV row per item of the 1,235-item Stage A inventory. In this conservative
ledger 34 observed instruction forms are conditional, 71 items have only
test links and 1,130 are unsupported. No entire inventory item receives
unconditional proof credit. This measures the named corpus, independently
of the additional codec and qualification cases. The denominator includes
unmapped language, library, tool, ABI, host and platform rows.

Rollback removes the offline directory and the added workflow steps, restores
the prior legacy replay command and reverts the parent documentation link.
No package publication, runtime flag, signature, pin, dependency or policy
change is needed. Keep qualification separate from the development examples.
