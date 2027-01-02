# Stage E compiler observer

Run these commands from the repository root in the same trusted checkout, Rust,
Lean and solver-on Z3 environment as the Stage D observer. The ordinary release
CLI and locked Cargo dependencies must already be available.

```sh
python3 -ISB tools/contracts/broad/build.py
python3 -ISB tools/contracts/broad/build.py --test
python3 -ISB tools/contracts/broad/test_capture.py
target/release/sigil-broad-capture < tools/contracts/broad/examples/region.source
```

The observer accepts exactly one ASCII source stream of 1–65536 bytes, named
`subject.sigil`. The `.source` files are ordinary SIGIL developer inputs. A
source can contain multiple modules. Ordered source imports describe the
compiler's resolution context for this unit. Package dependency verification
requires separate evidence. For ordinary CLI comparisons, stage the bytes under
the relative name `subject.sigil` in an empty directory and run the solver-on
`sigil check subject.sigil --host-profile ephemeral --json` there. Sorting the
name against the embedded Result source affects source IDs.

## What is checked

1. Decode and pin the reviewed ephemeral host profile. Use the ordinary
   solver-enabled checks, including linked v9 verification. Require zero
   releases and warnings, no entry grants, only the inner ring, untrusted
   modules, Public source annotations and Public typed function signatures and
   captures. The existing effective Internal return boundary of
   `tool::tool_main` is preserved. Reject authority declarations, actors,
   externs, capability and slot values, and actor metadata.
2. Require the compiler source map to contain the exact submitted unit. The
   only optional companion is the compiler-embedded `stdlib/sigil/result.sigil`
   needed by Result syntax. Both the path and the full contents must match the
   checked-in file at build time. No filesystem imports or supplied paths are
   accepted. The compiler names and interfaces include this module when used.
3. Reproject full CSIR from the original compiler cut. Compare the security
   report fingerprint and require fresh acceptance by the linked v9 checker.
   Compile the same input a second time through ordinary project compilation
   and compare AST, typed program, AIR, Wasm, formal identity, fuel and effects.
4. Replay effect desugaring, checked AIR lowering, memory lowering, fuel
   insertion and emission using the compiler routines, comparing full in-memory
   values and available pass reports before hashing. Check exact Wasm bytes
   including the host requirement. This tests repeatability and catches
   observation mismatches. The implementation of these compiler transitions
   remains trusted. Repeating a pass cannot exclude a shared translation error.
5. Use the locked wasmparser validator and decoder on the exact emitted bytes.
   Require the standard eight function imports in order with their expected
   signatures. The only callable imports are fuel and local allocation. The
   table is immutable in this instruction subset and contains defined
   functions only. Refuse other sections, a start function, extra custom
   sections, unsupported instructions and alternate module layouts.

Declared effects are preserved verbatim. The accepted rows contain local
`Alloc` and supported internally handled operations whose effect names begin
with `Local`. The compiler can lower
aggregates to local allocations even with an empty declared row. A row alone
cannot establish absence of allocation. The observer checks the private
performer's compiler-generated evidence parameters and excludes exported
handler requirements. It confers no host authority and executes no guest code.

## Observation format

A successful call emits one JSON object up to 4 MiB. A refusal emits no
observation. Field spellings are part of the local interface.

| Fields | Meaning |
| --- | --- |
| `source` | Lowercase SHA-256 of exactly the input bytes without path framing |
| `modules`, `interfaces` | Compiler module names and AST module objects in order. Each object contains `name`, `public`, `uses` as ordered `[path, public]` pairs and `exports` as public source function names |
| `effects`, `fuel_budget` | Reported effect names and compiler budget. A bounded execution proof requires separate cost obligations |
| `typed`, `desugared` | SHA-256 of the typed program's Rust Debug projection before and after effect rewriting |
| `a0`, `a1`, `a2` | SHA-256 of checked AIR, memory-lowered AIR and fuel-instrumented AIR. Each input includes the Debug projection plus security metadata, definition and value spans, and block multiplicities |
| `csir`, `inner`, `outer` | Complete original CSIR bytes and inner guest bytes as hex. Outer is null |
| `checker`, `lean` | Reported checker source fingerprint and Lean toolchain |
| `wasm` | Structured decoding with the indexing below |

Debug projections are build-local comparison aids. The captures bind the
original binaries, whose data segments and names can contain public source
material. Keep captures local and use only Public inputs.

The `wasm` object represents a validated core module version 1.

* `types` holds `[parameters, results]` with only `i32` and `i64`.
  `imports` holds `[module, name, type_index]`.
* `functions` lists defined bodies in order. Each object has `type`, expanded
  `locals` excluding parameters, and a flat `code` array including the final
  `["end"]`. Each instruction is an array beginning with its WAT mnemonic.
  Constants are signed. Indexed instructions use numeric indices. Blocks,
  loops and conditionals have empty block type. Branch tables use
  `["br_table", labels, default]`, and indirect calls use
  `["call_indirect", type_index, table_index]`.
* `exports` holds `[name, kind, index]` with kinds `memory`, `global` and
  `func`. These are actual guest exports, which can include synthesized
  initializers. `table` holds equal minimum and maximum sizes. `elements` is
  the single active function vector at table 0, offset 0, beginning at
  function index 8.
* `memory` is `[1, null]` for the one non-shared 32-bit memory. Loads and
  stores use `[mnemonic, alignment_exponent, byte_offset]`. Memory size,
  growth and fill include the memory index, and copy takes destination then
  source memory indices. `globals` holds one `["i32", true, bump_start]`.
  `data` contains ordered nonoverlapping `[offset, hex]` segments after the
  reserved prefix and below the initial bump pointer.
* `profile` is the hex payload of the final `sigil.host-profile` section.

## Developer examples

| Input | Entry | Intended result and features |
| --- | --- | --- |
| buffer | `tool__tool_main(p,n)` | The packed input prefix of length min(n,4), with an imported public helper |
| closure | `sample__add(x,y)` | x + y through a captured variable, a higher-order argument and an indirect call |
| enum | `sample__smaller(x,y)` | min(x,y) via a generic function and an instantiated enum |
| handler | `sample__add(x,y)` | x + y through a scoped operation and resume |
| loop | `sample__add(x,y)` | x + y via indexed writes, reads and a range loop |
| propagate | `sample__smaller(x,y)` | min(x,y) via tuples, early return, Result propagation and match |
| records | `sample__smaller(x,y)` | min(x,y) using a mutable record |
| recursive | `sample__count_up(n)` | max(n,0) via direct decreasing calls |
| region | `sample__add(x,y)` | x + y by copying a scalar out of a temporary region into an array |

These are compiler inputs. A functional claim must additionally specify the
entry, argument domain, resource assumptions, reference behavior and proof.
The observer accepts a wider instruction set and larger modules than the
downstream semantic checker. A successful observation alone grants no claim.
