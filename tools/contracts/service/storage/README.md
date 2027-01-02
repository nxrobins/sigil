# Storage contracts

The runtime and formal methods teams own this offline model. In
[Storage.lean.in](Storage.lean.in), `ServiceStorage.Allows p s c out reply`
relates a request to its permitted result and retained state. Use
`Allows p` as the interface for a service proof. Use `refines p s c e` to
substitute the executable model `step p s c e` for one call. The environment
`e` supplies a host outcome, including a candidate private name for a put.
The guest supplies only the request. No theorem here grants access, approves
a program or changes runtime checks.

## Domain and accounting

* Inputs are serial, decoded requests. The model uses natural numbers for
  authenticated owner, namespace, resolved key leaf and canonical file path
  identities. `Bytes` is a finite list of octets. Each disk is a finite map
  represented by a list of bindings. The first binding wins and `none` hides
  an older value. Only `atPath` and the next identity are disk observations.
* The policy pins an owner. Separate read and write maps return the first
  usable root for a namespace, or no grant. Two namespaces may select the
  same root. Read-after-write across separate grants requires the same root
  and key. A path predicate authorizes ordinary file writes. Each call
  rechecks the owner and its particular grant. A mismatch returns `denied`
  without changing disk or budget. A granted request with insufficient
  budget returns `exhausted` with the same guarantee.
* A funded request consumes one unit for get or delete and one plus the
  input body length for put or write, even on I/O failure, link refusal,
  interruption or lost acknowledgement. This is an abstract service
  charge before the operation. It makes no prediction about guest fuel,
  elapsed time, I/O volume or allocation. A stop before a call contributes
  no event. An environment stop after the debit contributes `interrupted`.
* `Disk.Fresh` requires each live identity to be below `next`.
  `Disk.Distinct` requires equal live identities to denote the same address.
  Allocation consumes a fresh logical identity, including when cleanup
  succeeds. Overwriting an existing regular file retains its identity.

## Outcomes

| Request | Completion | Failure and interruption |
| --- | --- | --- |
| Get | `value b` returns exactly the selected bytes, within the 5 MiB limit. | `missing` covers absence and host read failure, so it cannot prove absence. Oversize data gives `tooLarge`. A failed guest copy gives `ioError`. No disk change occurs. |
| Delete | `deleted` removes an existing binding. | Missing keys give `missing`. An unlink error gives `ioError`. A stop before unlink retains the binding. |
| Put | `published` replaces only the value address after staging at a vacant private name. The name is vacant again on completion. | `publishError` includes failure to acquire a name, partial staging and rename failure. Cleanup can fail. A private file may retain any prefix, including the entire body. Interruption during staging can also leave a prefix. All these outcomes preserve every visible key. |
| File write | `written` leaves exactly the new body. | `refusedLink` and open failure leave the target alone. A post-open `ioError` or interruption may leave any prefix, including the empty file after truncation. No old suffix is retained in this case. |

A committed put, delete or file write can instead produce `lost` if the
acknowledgement is interrupted. This is a model observation for a supervisor.
A guest cannot infer a commit from silence. Neither `lost` nor `interrupted`
is a new Rust ABI code. The model performs no automatic retry. A later
request starts with the retained disk and remaining budget. A new file
write starts from the beginning. A new put must acquire a vacant name.
A policy change requires a new trace from that state.

## Proofs and replay

`Effect` describes allowed outcomes using prefixes and extensional disk
frames. `operate` constructs concrete states by binding, staging, discarding
and renaming. Both use the declared selection, cost and identity rules.
`refines` proves inclusion for all choices, and `runRefines` lifts this to
every finite list of requests and host choices.

| Roots | Guarantee |
| --- | --- |
| `rejected`, `unfunded`, `paid` | Failed selection and exhaustion preserve the whole state. Any other result requires selection, an exact debit and a permitted effect. |
| `published`, `found`, `deleted`, `stableRead` | Successful operations establish the corresponding owner, root and value facts. Only publication, deletion or a lost acknowledgement can change a visible key. |
| `publication`, `writePrefix` | Successful rename restores vacancy, preserves all other addresses and uses a new identity given a fresh supply. An interrupted or failed file write respects the grant and the prefix rule. |
| `traceSafe`, `everyPrefix` | Every finite allowed trace and each prefix have an exact balance. They preserve freshness and distinctness under the initial assumptions, all ungranted addresses, historical temporary names and private temporary files present at the start of the segment. |
| `resumeWrite`, `resumePut` | A new funded, granted request completes when the host responds successfully. Put also requires a vacant name. There is no eventual-response premise in the safety proofs. |
| `examples` | A nonempty initial disk witnesses both identity assumptions. Checked cases include wrong owner, separate grants, exhaustion, link refusal, read-back, deletion, failed cleanup, collision, lost acknowledgement, zero-byte truncation, interruption, withdrawal of permission and explicit resubmission. |

From the repository root, use the pinned Lean toolchain.

```sh
cd proofs/lean
lean --stdin -t0 -j1 -M1536 -DmaxHeartbeats=800000 -DwarningAsError=true \
  < ../../tools/contracts/service/storage/Storage.lean.in
```

The 16 root reports should use only `propext`, `Quot.sound` and
`Classical.choice`. The service runner also bounds the replay time.

## Host correspondence remains an assumption

The model starts after ordinary authorization, guest memory checks, decoding
and input limits. A host mapping must establish the correct owner and policy,
usable canonical roots, the exact key-to-leaf mapping, valid guest buffers
and UTF-8 where required. The current limits include 256 namespace bytes,
1,024 key bytes, 64 KiB of file path and 5 MiB per input body. Lean quantifies
over all finite bodies and does not validate those input limits. It checks the
get result size. ABI packing, trace logging, compiler correspondence and
runtime metering remain outside this contract.

For correspondence, assume stable parents and bindings, no interfering
operations, no aliases between distinct addresses, ordinary files,
no-follow behavior on the write target, exclusive temporary creation,
prefix writes and a rename that either commits the complete file or leaves
the old destination intact. In particular ordinary paths are disjoint from
the KV store. This excludes configurations with overlapping file grants and
KV paths. No theorem covers crash recovery, arbitrary concurrent observers,
durability, exactly-once execution or an unresponsive host.

The [current runtime](../../../../crates/sigil-runtime/src/ephemeral.rs)
uses `kv_publish` with up to 16 attempts to acquire a private name and
best-effort cleanup. The model abstracts the attempts to final acquisition
or failure. Selecting an occupied name models failure to acquire a free
name within that search. The name is never overwritten. The old fixed
`*.kv.tmp` address is represented separately as `legacy`. The
[M6 record](../../../effects/host_replay.py) distinguishes historical
observations from the current implementation. This module imports only
`Std` and proves its own model properties. It does not replay M6 or prove
the Rust shims, operating system or filesystem implement these transitions.
