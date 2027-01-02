# Stage G — signed Public scans

The goal is to qualify the four protected routes on hosted Linux and macOS arm64, enforce a worker memory ceiling and reject rollback of both local records. M8 remains paused. This is a separately built engineering profile. It has no release approval. The stock executables refuse the new switches even with the fixed M5 pilot enabled. The M5 catalogue, wire formats, dependency pins, state and route behavior stay unchanged.

## Claim and limits

A successful call returns the **actual guest output and actual fuel charge** after the supervisor independently computes both from the reviewed specification and checks the response. Admission requires all of the following.

1. The operator launches the exact approved binary, selects one private configuration, fixes the route and classifies the entire input and output as Public. No caller supplies a key, policy, profile, grant, certificate, proof, worker or deployment path.
2. The descriptor has the correct profile, Ed25519 approval, platform, domain, generation, budget, dependency hashes and host. Both locked records must agree with a fresh signed response from the independent witness. Installation replays the [Stage D checker](../guest/prove.py) on a private snapshot of the signed data. It repeats the ordinary check, capture, translation checks, proof reconstruction and Lean kernel check against the full record. Approval alone cannot discharge a proof.
3. Before a guest starts, the supervisor validates the entire input and computes the required result and charge. The isolated worker repeats validation on the same immutable invocation. Each fresh worker compiles the exact signed source with the solver enabled and no accepted solver cache hits. It checks the live v9 security report, linked CSIR verdict, stable certificate, empty effects, empty entry capabilities, host profile, entry and exact emitted inner Wasm. Only the three volatile solver counters are normalized for the certificate digest.
4. The worker executes only its own fresh compiler output using the ordinary ephemeral engine with empty grants and no capabilities. The supervisor checks the nonce-bound request digest, output and debit and rechecks deployment and lease identity before releasing bytes. No failure path retries or delegates to another route.

The `signed-public-scan-v2` profile accepts helper-free, single-module [Stage D scans](../guest/README.md) with width and stride one and a single `tool__tool_main` export at function index 8. The reviewed specification has hit `i`, finish `n`, a single comparison and a checked update. Expressions are bounded trees of signed i64 constants, `i n a b key`, addition and subtraction. The full Stage D proof must also succeed. A newly reviewed program needs its own deployment approval. No source or module allowlist is extended.

The maximum raw input is 4,096 bytes. A signed interval applies to **all bytes**, including any key and bytes after the first hit. Keyed input requires a first byte. The remaining data, or the whole plain input, is scanned until the first hit or end. The answer is the prefix before the cut or the suffix from it. The exact charge is the cut index plus one. Checked arithmetic overflow, unrepresentable MCP text, insufficient fuel and budgets outside 1 through the signed cap (at most 4,097) refuse before guest execution. The HTTP route fixes its fuel to that cap. Guest fuel cannot pay for proof checking.

Secret data, grants, declassification, writes, persistent state, actors, host effects and the broader Stage E and F theorems have no admission through this profile. No native correctness, availability, sensitive-data or general compiler correspondence claim follows. The [risk register](../../../docs/RESIDUAL_RISKS.md) stays in force, including SR-017 and SR-022. Restriction to Public input and reviewed read-only scans excludes reliance on general secret-flow and returned-buffer guarantees under SR-025, SR-026 and SR-039.

## Build and reproduce

Use a trusted clean workspace, Python 3.11+, the pinned Lean toolchain via elan, Rust, OpenSSL 3+ and the existing verified Z3 distribution. Set `Z3_SYS_Z3_HEADER` to its include/z3.h and use the workspace's solver build settings. Linux uses the pinned bin/libz3.so, macOS the corresponding lib/libz3.dylib. Run from the project root.

```sh
cargo build --release --locked -p sigil --bin sigil --features solver
python3 -ISB tools/contracts/guest/build.py
g=tools/contracts/protected
python3 -ISB "$g/model.py"
python3 -ISB "$g/build.py"
python3 -ISB "$g/build.py" --enable --test
case "$(uname -s)" in
  Darwin) python3 -ISB "$g/memory.py" --qualify ;;
  Linux) python3 -ISB "$g/linux_limits.py" ;;
  *) exit 1 ;;
esac
python3 -ISB "$g/test_protected.py" -v
```

The default build produces only an unsupported response under `target/release/protected-disabled`. The explicit build produces a library, launcher, private worker and floor witness under `target/release/protected` using locked dependencies. Test-only clients and the intentionally faulty peer never belong in a deployment. Never sign those binaries with a deployment key. The [workflow](../../../.github/workflows/contracts.yml) also runs [guards.py](guards.py) against ordinary solver and fixed-pilot builds of all three stock launchers.

[Admission.lean.in](Admission.lean.in) checks 27 roots together with the Stage C kernel and Stage D guest semantics. `agrees` connects checked arithmetic to the scan oracle. `admitted_guest` derives the modeled output slice and metered charge from the matched guest and slice proofs and initialized memory. `protected_call` proves ordinary acceptance, empty grants and resource inequalities from the admission predicates. `before_effect`, `single_attempt`, `fail_closed`, `advances` and `no_restart` cover refusal, withholding and state transitions. The signed launcher pins this model. The shared proof is checked at qualification, and the specific guest proof is checked on each installation. The additional `both_restored`, `retained_quarantine`, `witness_loss`, `fresh_receipt` and `witness_advances` roots cover the agreement rule, spent generations and loss of authority. They assume live, unforgeable receipts and an independently protected, non-clonable witness.

The model assumes sound signature and identity checks, correct predicate implementations, source and representation correspondence, initialized memory, a valid ordinary verdict, trusted replay and actual isolation. Rust, Python elaboration, toolchain, native libraries, OS, transport, storage and engine correspondence are trusted. The theorem does not prove the Rust implementation equivalent. Preserve [Stage D assumptions](../guest/README.md) and the [fixed pilot security boundary](../../../crates/sigil-runtime/src/ephemeral/pilot/companion/required.rs).

## Platform qualification

Linux x86-64 GNU retains the existing kernel address-space ceiling. [linux_limits.py](linux_limits.py) reads the soft and hard CPU, file size, core, descriptor and address-space limits of the actual waiting worker before sending D1. It requires a matching executable, 16 GiB in the normal case, 8 GiB under a smaller inherited limit, and the same stable v9 certificate in both cases.

On Darwin arm64 the signed target is `darwin-arm64-jetsam512`. The [native bridge](memory.c) replaces the private worker image in the same PID and process group before reading stdin. It requests fatal active and inactive 512 MiB physical-footprint limits and requires matching kernel readback after re-exec. A missing interface, observed smaller limit or failed readback stops the worker. The trusted transport clears the initial environment. The re-exec marker alone cannot establish the limit.

The bridge adds a small [FFI boundary](memory.rs) to the private Darwin worker. It depends on a private, version-sensitive [Apple spawn interface](https://github.com/apple-oss-distributions/xnu/blob/main/libsyscall/wrappers/spawn/posix_spawn.c#L2036-L2055) and [kernel enforcement](https://github.com/apple-oss-distributions/xnu/blob/main/bsd/kern/kern_exec.c#L4343-L4359). Run the [qualification probe](memory.py) on each proposed host build before approving its binary. It needs room for one 528 MiB child. With identical allocations the 544 MiB control must complete and the production 512 MiB setting must terminate the child by SIGKILL. Scaled controls also check the PID, process group, marker, smaller inherited ceiling and mismatched readback. A physical footprint bound and a virtual address-space limit measure different quantities. Retain the existing engine, CPU, descriptor, wall and aggregate supervision limits.

## Operator procedure

* Keep the supervisor, trusted configuration **including its verification key**, release, staging root, checkout, interpreter, Lean sysroot, Cargo outputs, libraries, loader settings and all ancestors under operator control. Use absolute paths, private 0700 directories, single-link 0600 data files and a 077 umask. Keep the worker, its stdin and the administrative `--describe` operation private. Only the supervisor enforces deployment approval, proof replay and rollback state. Never expose the raw worker as a service.
* Maintain two separately locked local records and run the [floor witness](floor.rs) independently of the supervisor and the filesystem being restored. The witness owns a single generation, statement digest and quarantine bit. Its Ed25519 signing key is generated in memory, never written to a file and has no import or restore operation. Disable process snapshots, cloning and debugging across this boundary. Protect the private socket, executable, account and operator channel. The witness must outlive all launchers in its domain. A full machine or process-memory rollback is outside this guarantee.
* Use a trusted launcher environment and an isolated operator account. The shared [M5 transport](../../../crates/sigil-runtime/src/ephemeral/pilot/companion/deployment/isolated/process.rs) retains a ten-second worker deadline, an eight-second CPU limit, zero core and file-size limits, 64 descriptors, a fresh store and at most four worker permits per profile process. Linux x86-64 GNU also requires the 16 GiB address-space limit. The Darwin worker requires the kernel footprint bound above. Do not enable on an unqualified host. Bound total resources across supervisor processes externally. Proof replay has its own 180-second outer limit and retains the checker's inner limits.
* Use a dedicated Ed25519 operator key and a fresh witness domain. Use a new deployment directory and pre-create separate private `anchor` and `ledger` directories below the state root. Review the Public scope, entry, input domain, validator, canonical specification, source, proof, exact toolchain and deployment identities independently. The descriptor is supplied by the operator through a trusted path. A self-selected descriptor from a client has no authority.

In a separate supervised process, create a fresh private socket directory outside the deployment. Use a canonical absolute path at most 72 bytes long and a final socket name of `floor`. Run the following with the operator public key in lowercase hex.

```sh
umask 077
mkdir -m 700 "$WITNESS_DIR"
target/release/protected/sigil-protected-floor "$WITNESS_DIR/floor" "$PUBLIC_KEY"
```

The single output line contains the witness public key followed by the domain, both lowercase hex. Record them through the trusted operator channel as `FLOOR_KEY` and `DOMAIN`. The domain is the SHA-256 digest of ASCII `SIGIL-FLOOR-DOMAIN`, byte 1, the 32-byte operator public key and 32-byte witness public key. Independently confirm both keys before approval. The witness stays running. It never receives guest input, output or a private operator key.

In the deployment session, prepare an **unsigned** proposal.

```sh
umask 077
d=tools/contracts/guest/qualification
python3 -ISB tools/contracts/protected/prepare.py \
  "$d/D1.program.json" "$d/D1.spec.json" "$d/D1.source" "$d/D1.review.json" \
  "$DEPLOYMENT" "$STATE" --invariant count --route forge \
  --floor "$WITNESS_DIR/floor" --floor-key "$FLOOR_KEY" \
  --key "$PUBLIC_KEY" --domain "$DOMAIN" --generation 1 --minimum 0 \
  --limit 4096 --low 0 --high 255 --budget 4097
```

The proposal contains `config.json`, `approval.message`, a data-only release and a staging directory. Use `--launcher` for the exact embedding binary on the library route. Check the message equals ASCII `SIGIL-PROTECTED-SCAN`, byte 2, raw domain and witness key (32 bytes each), minimum and generation (unsigned 64-bit big endian each), and the 32-byte SHA-256 digest of the exact configuration including newline. V1 approvals are ineligible. The fixed-size statement lets the witness validate approval without parsing deployment files. After review, use the separately controlled signing system and place the raw 64-byte detached Ed25519 signature in `release/approval.sig`. The proposal tool never reads a private key. Test keys are disposable.

Provision once for a brand-new domain with minimum zero. Open consumes the generation even on a later request refusal. A one-shot Forge process therefore needs a fresh approval for its next launch. Library, MCP and HTTP can make multiple calls while the owner remains live.

```sh
launcher=target/release/protected/sigil-protected
config="$DEPLOYMENT/config.json"
"$launcher" --provision-functional-contract "$config"
"$launcher" --require-functional-contract "$config" forge --fuel 3 --input-hex 00004142 --json
```

D1 returns hex `4142` and charge 3. The other routes require their own approvals. They use the same required flag and configuration followed by one of the following forms.

| Route | Interface |
|---|---|
| Library | `Required::open(path, Route::Library)` owns the lease. Call `owner.calls().execute(Some(source), public_input, fuel, &IoGrants::none())`. Dropping the owner retires all cloned handles. The `library SOURCEFILE` diagnostic client accepts one JSON object per line such as `{"input_hex":"00004142","fuel":3}`. |
| MCP | `mcp` uses newline JSON-RPC. Only `sigil_forge` is callable with exact source, text input and fuel. Existing operator grant or resource override settings cause refusal. |
| HTTP | `serve 127.0.0.1:0 FUEL` prints its loopback address. Send one HTTP/1.1 `POST /contract` with Host, explicit Content-Length and raw bytes per connection. The response includes `X-Sigil-Fuel-Consumed`. Loopback offers no client authentication. Restrict access externally. |

## Failure, rollback and qualification

Unsupported modes, failed proof replay, unmet deployment assumptions and rejections are distinct startup outcomes. Request failures withhold all guest bytes. Invalid inputs do not consume guest fuel. Live identity, worker, transport or result failure retires the owner and attempts to quarantine the witness before persisting quarantine in both 114-byte records. If recording fails the owner stays retired. Missing, corrupt or disagreeing records block startup. No payload or client data belongs in the audit records.

Each witness request contains a fresh 32-byte challenge, operation, domain and both complete records. The supervisor checks a domain-separated signature over the entire request. The witness compares the expected predecessor with its current record. Only a correctly approved, strictly higher generation or quarantine of the current approval can change it. It changes state before acknowledging. Calls check identity before dispatch and again before releasing bytes. A lost reply, torn write, absent process, replayed receipt or coordinated restoration of old records leaves the deployment unavailable.

Stop the owner to withdraw. Preserve and reconcile the protected state externally if a write failed. Never re-provision, silently repair, reuse an old signature or lower a floor. A replacement must be freshly reviewed and signed with minimum equal to the last consumed generation and a strictly higher generation, even when returning to the previous program. Disabling required mode leaves the deployment unavailable.

If the witness dies, every approval in its domain is permanently unusable. Starting another process at the same pathname yields a different key and domain. Retire all old owners, preserve audit records and require a fresh operator review, new state directories and new signatures for the new domain. The old generation counter never resumes. This deliberately sacrifices automatic recovery. A cross-domain durable high-water mark would require a separately managed durable authority.

The [integration suite](test_protected.py) compares three programs against ordinary solver-on Forge, including the fuel cliff. It exercises all four real routes, disabled builds, altered evidence with a fresh signature, stale ownership, malformed state, rollback, unexpected worker exit, response binding, incorrect outputs and charges. The [library client](test_client.rs) checks actual grants and retired handles. A passing suite is engineering evidence only. Require independent, commit-bound review, clean export replay, real platform controls and the [release evidence process](../../../docs/release-evidence/README.md) before deployment. Never promote a skipped, missing or synthetic result.
