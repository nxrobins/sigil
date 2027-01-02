# Stage D — translation validation for the checked core

The goal is an offline, per-compilation check from reviewed Public companions to exact guest bytes. Keep the linked security verdict mandatory, preserve every ordinary admission and fuel check, and leave M8 paused. The output is inert. No compiler, runtime, certificate or release path consumes it.

## Replay

Run from the workspace root with Python 3.11+, the existing pinned Lean and Z3 prerequisites and Rust. The build uses the locked compiler libraries with solver and functional capture. Build the ordinary binary first to populate the Cargo cache. The observer links only artifacts selected from the locked build. Use a trusted checkout, toolchain, library path and target directory.

```sh
cargo build --release --locked -p sigil --bin sigil --features solver
python3 -ISB tools/contracts/guest/build.py
python3 -ISB tools/contracts/guest/test_front.py -v
python3 -ISB tools/contracts/guest/test_guest.py -v
python3 -ISB tools/contracts/guest/qualification/test_blind.py -v
mkdir -p var
d=tools/contracts/examples
set -- "$d/pair.program.json" "$d/find.spec.json" "$d/pair.source" "$d/pair.review.json"
python3 -ISB tools/contracts/guest/prove.py "$@" --emit > var/guest.json
python3 -ISB tools/contracts/guest/prove.py "$@" --evidence var/guest.json
```

Use the [companion instructions](../README.md) for new programs. The human review binds an independently chosen specification, revision and exact implementation. Review implies no authentication or execution privilege. Supply the same invariant hint on both runs. The optional `--wasm PATH` requires an exact match to a regular file. Without a mode the command proves and returns a compact summary. `--statement` emits inspection-only JSON with generated Lean text and makes no proof claim. The checker accepts no Lean input.

Version 1 of `sigil-guest` carries the binding, entry, profile, empty grants, observer and ordinary executable fingerprints, checker sources, Cargo lock, local platform, capture, theorem digest and axiom reports. It uses canonical ASCII JSON and a transport checksum. Rebuild evidence after changing tool identities. Verification always recompiles, rechecks the transitions, rebuilds the theorem from fresh local data, runs Lean and compares the complete record. A digest alone cannot establish a verdict. Missing prerequisites, unknown shapes, disagreement, proof failure and resource exhaustion give no guest claim. Earlier stages can still be checked separately.

The [validation record](VALIDATION.md) lists the proof boundaries, regression checks, timing measurements and rollback procedure. The [independent qualification](qualification/README.md) retains the original blind failure, the later regression proof and the fresh challenge. Run `python3 -ISB tools/contracts/guest/benchmark.py` to measure ordinary checks, funded calls, proof generation and full evidence replay on the two search fixtures. The benchmark compares the fresh inner Wasm fingerprint, result, fuel and theorem on every iteration. The evidence separately binds the ordinary and observer executables.

## Returning a slice

Both sides of a split at a computed index are supported. For a `tool_main` scan, set `output` in both the implementation and the specification to `prefix` or `suffix`. Each hit and finish computes a cut `v` in the inclusive interval from zero to the data length `n`. The prefix selects the first `v` bytes. The suffix starts after those bytes and returns `n - v` bytes. The optional key is outside the data. Use the guest companion commands for either orientation.

```sh
python3 -ISB tools/contracts/guest/slices.py render PROGRAM > SOURCE
python3 -ISB tools/contracts/guest/slices.py propose PROGRAM SPEC SOURCE
```

Inspect the proposed binding and exact source before saving the reviewed record. Stage C establishes the cut and cost using the original bounded prefix theorem. The guest binding covers the actual orientation, specification, implementation and erased source. The guest theorem then proves the selected address and length, the inverse of the packed representation, and that memory there reads exactly `xs.take v` or `xs.drop v`. This includes an empty result at the end of the page. The original Stage C interface and its qualification pins are unchanged.

## Checked boundaries

* **Source through typed trees.** The ordinary solver-enabled CLI and an isolated observer must agree on the CSIR and inner module. The observer requires a single ASCII source, module `tool`, one exported function, no effects, releases, warnings, grants or outer module, and the pinned ephemeral solver profile. It reprojects the original security input and calls the linked v9 checker. The frontend independently parses the canonical subset, resolves names, arguments, calls and labels and reconstructs the typed projection. Desugaring must be identity.
* **AIR.** The frontend reconstructs the initial graph, including operand positions, branches, merge blocks, short circuiting, calls, value types and security metadata. Memory lowering must leave the graph unchanged. Read-only scans use initialized bytes. The metered graph must match the independently inserted unit charges at direct calls and loop tests and the compiler budget calculation.
* **Module.** The observer applies the existing pilot's Wasm feature ceiling. The independent decoder matches the full canonical encoding derived from the metered graph, including ordered types and imports, function indices, table, memory, global, exports, elements, bodies, names and the final profile. No startup code, extra sections, data, indirect calls or second ring are admitted. Of eight declared imports only fuel decrement can be invoked. The Lean theorem checks a second serialization against every byte and the equality of all inlined callees to their earlier definitions.
* **Execution.** The model interprets stack-balanced groups of Wasm instructions over locals. Scalar proofs require safe intermediate signed arithmetic and the reviewed postcondition for all inputs satisfying the precondition. The debit trace counts nested calls, including evaluated unused arguments and only the selected paths. Scans prove initialization, preservation or early return at each byte, and the final return with the actual register layout. The rank is remaining bytes plus one. Paired scans skip a second debit within a group, including the odd tail. A miss pays for the final test. For every natural cooperative budget the result agrees with the funded trace or the exact paid prefix on exhaustion.
* **Limits.** The module must be under 4 KiB. Direct scalar helpers form an acyclic graph. Calls inside scans are outside the scan cost contract. Scans require at most 4,096 bytes counting the optional key, wholly inside the initial 65,536-byte page. The argument memory must agree with those bytes. Packed results describe a checked slice within the data after the optional key. Value-only folds have no tool ABI claim. The proof uses Stage C's 256 KiB statement cap, pinned Lean at trust zero, one thread, 1,536 MiB, 800,000 heartbeats per command and 45 seconds. Both theorem audits allow only `propext`, `Quot.sound` and `Classical.choice`.

## Trust and scope

This is a theorem about a finite guest model under explicit input and host assumptions. Trust remains in specification review, compiler observation and projection, the data parser, transition checks and theorem generation, the mapping of instruction groups and pure guards to Wasm behavior, the host model, local toolchain and Lean kernel. The model treats memory as read-only and the single allowed host call as a cooperative debit. No result extends to arbitrary Wasm, a live engine, OS scheduling, hostile hosts, general packages, I/O, secret data or authorization. The standalone checks never waive security diagnostics, timeouts or fuel limits.

Run `python3 -ISB tools/contracts/guest/legacy.py var/guest-legacy` with a fresh destination for the separate `legacy-replay` record. It runs the original M2–M4 route for all eight fixed M1 subjects, checks proof outputs and freshly re-exports each subject. Three are modeled guests and five are negative controls. The two diagnostic-only records have no guest. This preserves the original proof population and grammar without promoting a refusal to a guest theorem.
