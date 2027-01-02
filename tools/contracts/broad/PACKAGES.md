# Local package checks for the offline guest proof

Run from a trusted checkout with the [guest prerequisites](../guest/README.md). Both release binaries must come from that checkout.

```sh
cargo build --release --locked --offline -p sigil --bin sigil --features solver
python3 -ISB tools/contracts/broad/build.py
python3 -ISB tools/contracts/broad/packages.py check tools/contracts/broad/packages/limited.json
python3 -ISB tools/contracts/broad/packages.py check tools/contracts/broad/packages/specialized.json
python3 -ISB tools/contracts/broad/test_packages.py -v
```

Each `check` prints a freshly computed subject binding. The result has `authority: false`. A successful check establishes agreement between the package compilation, a separate project compilation and the broad guest observation. A functional claim additionally requires a successful proof for that exact binding and its reviewed contract.

## Review the input

[limited.json](packages/limited.json) contains the complete manifests, sources and SIGIL lock for two local packages. The root `trial/tool` imports `trial/helper`. Its public entry combines a pointer with the smaller of a length and four. [specialized.json](packages/specialized.json) also calls an imported generic identity function, which the compiler specializes to `id__i64`. For nonnegative lengths and valid guest buffer inputs, both examples describe a prefix of at most four bytes. Neither example reads or writes the buffer, requests grants or needs an outer ring. The additional call in the second example changes the accounting. The proof for each guest must cover its own fuel and memory requirements.

The examples use ordinary SIGIL manifest syntax. Their repeated-digit evidence hashes are fixture metadata only. They establish no provenance or approval. Do not publish these local fixtures as registry packages.

A document contains exactly `version` (integer 1), `root` (namespace/name), `nodes` and `lock`. Each node contains a `manifest` and a `sources` object mapping module names to literal source text. Each source ends in LF and has no CR or trailing spaces or tabs. The module keys must agree exactly with the manifest's ordered module list. Names are unique across the closure. The root owns `tool` and exposes the public entry `tool_main(i64, i64) -> i64`.

- Use resolver order for nodes, with at most eight packages and sixteen modules. The root and all dependencies are workspace selections with explicit pins. The profile excludes optional dependencies, enabled features, registries, ambient modules, releases, private data labels, outer code, host services and grants. It permits pure code and the allocation effect subject to the guest checker.
- Supply ASCII JSON with unique keys, at most 65,536 bytes, 4,096 values including keys and depth 24. Compiler input and evidence files are individually bounded at 65,536 bytes. Oversized or unsupported inputs fail closed.
- The document provides no executable, command options, external certificate, lookup path or additional source location. Lock locators and manifest references are data. The checker never follows them to load the reviewed package. The ordinary compiler resolves a fresh lock entirely inside a private temporary directory.
- To prepare a proposal, omit only `lock`, then run `python3 -ISB tools/contracts/broad/packages.py lock INPUT.json > PROPOSED.json` with a new output path. The compiler validates the dependency selections, including their existing content hashes. Review the entire proposal separately. Verification requires the exact fresh lock and never updates supplied pins.

## What is checked

1. The checker writes canonical manifests and source files into a private directory under generated names. It makes the inputs read-only, runs the ordinary offline resolver and checks the selected manifests, content hashes and exact lock against the document. It snapshots the staged package trees and checks their contents again after compilation.
2. It runs the solver-enabled `check --package`, `package-evidence` and ordinary project `check` commands under the ephemeral host profile. It requires linked model 9 security checks, no checked releases, verified solver decisions and an empty entry capability set. It compares the package and project CSIR fingerprints, security checker and Lean identities, effects, ownership and exact inner Wasm bytes. It independently reconstructs the graph, source, public API and compiler artifact preimages and checks the freshly generated evidence files against the original package certificate.
3. It observes the same ordered module texts as a single source. The captured security projection and guest bytes must match. The offline binary encoder must reconstruct the complete inner module with the intended entry type, profile and all compiler-selected public exports. Every qualified import uses `namespace::module` with the actual owner's namespace. The observed direct edges must equal both the compiler-derived imports and the pinned dependencies. A transitive edge alone is insufficient.
4. The whole canonical document digest binds manifests, dependency identities, source text and the lock. Changing a helper can invalidate a proof while the caller stays unchanged. A metadata-only change can leave the entire guest and CSIR unchanged while changing the graph, document and artifact. Any review or replay must pin the **document** digest as well as the guest. In the Python API use `packages.check(document)` to obtain the source and binding, then `packages.match(binding, fresh_capture)` before proof. The latter alone cannot distinguish metadata-only changes.

The package certificate is local and unsigned. This path relies on the ordinary solver-enabled compiler, resolver, observer, Python checks and trusted local tools. It does not authenticate publishers, load saved evidence, run a guest, establish a general compiler-correctness theorem or change production admission, signing, capability or resource decisions. In particular, package certificate replay without the ephemeral host profile cannot substitute for these fresh compilations.
