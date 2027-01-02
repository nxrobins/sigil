# Functional contracts

The engineering goal is [Stage G signed Public scans](protected/README.md). Only the separately enabled Stage G launcher and library can require this profile. Stages A–F remain offline, the ordinary security pipeline and fixed signed pilot retain their own rules, and M8 remains paused.

See [Stage F service contracts](service/README.md), the [service qualification ledger](service/qualification/README.md), [Stage E requalification](broad/requalification/README.md) and the [general component interface](broad/README.md). [Stage D](guest/README.md) connects the checked core to exact guest bytes. Stages A–C below supply the baseline, contracts and core proofs.

## A. Measure ordinary behavior

Run from the workspace root with the pinned Rust, Lean and solver prerequisites.

```sh
python3 -ISB tools/contracts/freeze.py --test
python3 -ISB tools/contracts/test_freeze.py
python3 -ISB tools/contracts/freeze.py --ledger
```

The ledger joins the two existing inventories by layer, item, owner and witness. All 1,235 items start as inventory-only. The existing functional workflow regenerates the compiler observations and checks the complete inventory, both memory rings, 98 source pins and the 324 required security cases with one intentionally ignored fixture generator. These checks complement the ledger. A match has no functional or deployment authority.

Group the ledger by `review_links` to follow 11 operations through the production declarations. For example, `debit` links the source loop, AIR debit, Wasm call, ABI import and ephemeral runtime. A source form can have several lowerings. Each link is a review aid. The WAT witness shows an instruction somewhere in the frozen corpus and does not assert that a particular input reached it. The other 1,196 rows are explicitly unmapped. No chain has a compiler correctness claim.

The private and public suites retain different coverage requirements. Public sources include all three compiler lanes here. The ordinary compiler parity test requires solver-off mode. Keep the separate solver-on and solver-off corpus expectations including the documented C003 to I013 refusal mapping. All 104 fixtures compile through the parity harness, including both structural probes. Their AIR shape is still checked independently in the solver lane. The compiler emits additional verifier node details in debug builds. The thirteen differing I013 diagnostic pairs are bound to the same rejected sources by tests/parity/release-diagnostics.tsv. Run both debug and release parity, preserving both complete messages. The other fields and all other rows must agree in both profiles.

The pre-extension 283-row digest excludes comments and new solver entries. Compare it independently from the new partition. Use `--candidate` only to print proposed pins for review. Never refresh these files to resolve an unexplained change. Inspect all row differences, pin changes and the corresponding behavior before updating any fixture.

### Review procedure

Record the source tree, build profile, measured time, peak memory where available, exact test counts, diagnostic differences, effect and grant changes and the separately replayed proof roots. Reject zero-test successes, absent lanes, stale evidence and unknown results. The verifier must reproduce the statements and select additional refusal cases. Any change of authority, accepted security assumptions or runtime limits blocks promotion.

## B. Bind an offline subject

Build the ordinary solver-enabled CLI and run the binding-only checks from the workspace root.

```sh
cargo build --locked --release -p sigil --bin sigil --features solver
python3 -ISB tools/contracts/test_contract.py
d=tools/contracts/examples
python3 -ISB tools/contracts/contract.py bind "$d/pair.program.json" "$d/find.spec.json" "$d/pair.source" "$d/pair.review.json"
```

For a new program use the data grammar in the examples and [specification](SPEC.md). The `render PROGRAM` command outputs plain SIGIL. The `propose PROGRAM SPEC SOURCE` command prints the declaration to review. Review the source, the specification, every helper precondition, program and candidate binding independently. Supply the selected binding separately to `bind`. Proposing a change carries no approval. Never source the expected digest from the untrusted program itself.

Helper identifiers render into a reserved namespace to prevent intrinsic lookup from changing their meaning. No companion fields are passed to the compiler. The checks include erasure, re-binding after mutation, duplicate declarations, recursive calls, bounds, missing keys and invalid witnesses. The binder alone proves no output property.

## C. Prove a core claim

```sh
d=tools/contracts/examples
python3 -ISB tools/contracts/verify.py "$d/find.program.json" "$d/find.spec.json" "$d/find.source" "$d/find.review.json" --obligations
python3 -ISB tools/contracts/verify.py "$d/pair.program.json" "$d/find.spec.json" "$d/pair.source" "$d/pair.review.json"
python3 -ISB tools/contracts/test_verify.py
python3 -ISB tools/contracts/test_runtime.py
python3 -ISB tools/contracts/qualification/test_qualification.py -v
```

See the [independent qualification report](qualification/README.md) for the two previously sealed tasks. The replay checks the original statement commitments, frozen verifier files, proof reports, independent reference lemmas, ordinary execution and fresh bindings for each incorrect variant. Only these two tasks are open.

The inspection command returns the exact generated theorem and required conditions without a proof claim. A successful proof command reports the statement hash, binding, compiler outputs, checker sources, pinned Lean revision and audited axioms. The theorem quantifies over the core input domain. An unsuccessful search or limit can also cause refusal for a correct program.

**Trust boundary.** The ordinary compiler independently decides whether the rendered source is acceptable. The JSON decoder, type and scope checks, substitution of direct calls, fixed theorem generator, erasure to source, Lean installation, kernel and local operator environment remain trusted. Theorems concern the closed Lean terms supplied for checking. There is no general proof that a frontend or the compiled bytes implement them. An input file cannot specify paths, import modules, choose an executable or inject Lean. The optional CLI path is a trusted local test setting. The code operates only on Public, data-only companions. No existing checker imports it. Its output is not a certificate or release decision.

### Write another program

Use the examples as data templates. Supply version 1 and a positive specification revision. Use distinct identifiers for the function, immutable parameters and each earlier helper. Use conventional ASCII identifiers of at most 31 characters starting with a lowercase letter. The prefix contractfn_ is reserved. All documents are ASCII with no duplicate fields. Bound each to 64 KiB, 24 nested levels and 1,024 nodes. Helper expansion is bounded and the final goal is limited to 256 KiB. Proof replay uses one Lean thread, trust level zero, a 1,536 MiB Lean memory setting, 800,000 heartbeats per command and a 45 second timeout. The proof audit permits only propext, Quot.sound and Classical.choice.

The expression language is prefix JSON. For instance, `["+", "x", 1]` adds one. Arithmetic supports +, - and multiplication by a literal. Conditions use ==, !=, <, <=, >, >=, &&, || and !. Use `["if", condition, yes, no]` at result positions or nested in either branch. A direct call uses `["call", "helper", arg1, arg2]`. Conditions inside a postcondition may refer to result. The verifier checks intermediate signed bounds even if a subsequent operation would undo overflow. A helper must be declared before use. Arguments to a helper must be safe even when unused.

The scan vocabulary has five values. The data length n excludes the optional leading key. A plain scan sets key to zero. The zero-based index i counts earlier bytes, b is the current byte and a is the accumulator before this iteration. Only finish cannot use b. A unit stride and a group width of one or two are supported. Choose prefix with tool_main for a packed slice or value with a distinct entry for a pure integer answer. The latter proves a fold over a mathematical list of input bytes with no tool ABI claim.

The default invariant count requires a between 0 and i. Other checked hints are bytes (0 through 255), sum (0 through 255 times i) and signedSum (absolute value no more than 255 times i). Pass a hint with `--invariant`. Lean checks the initial condition, maintenance, stopping branch and end condition for every reachable length. Hints never change the rendered source.

The proof uses structural recursion on the unprocessed suffix. A mathematical fold specifies the answer and debit indices. The fallible evaluator either traps, returns a value or performs a debit. The simulation theorem rules out traps under the proved obligations. The meter then preserves exactly the first funded debits, including exhaustion. Pairing steps preserves the mathematical answer. For packed slices the read-only, initialized memory assumption includes the whole raw input and a base below 2³¹ minus one. No proof concerns a mutable external alias.

The search example has a separate proof against the standard library's first matching index. It is never imported by the generic checker. The separate runtime comparison exercises the ordinary solver-enabled host, with fresh certificates and empty grants, on 124 Public vectors per search implementation, both funded and one unit short. It tests the compiler boundary without claiming a theorem about that boundary.

Run `python3 -ISB tools/contracts/measure.py` for 20 local samples per search program. This optional report times ordinary compilation, ordinary guest calls, statement generation and full offline proof replay. It checks the outputs and records timing only after every attempt succeeds. See [local validation](VALIDATION.md) for the test inventory, measurements and limitations.
