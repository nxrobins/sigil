# Stage F · Offline effect and service contracts

The working goal is to prove how a service composes its imports, including
denial, errors, cancellation, retained partial effects and resumption. Keep
all security checks and authority unchanged. M8 remains paused. The model
covers **Public data and finite serialized observations**. No tool in this
directory issues a grant, authorizes a guest, signs a policy or accepts
evidence for execution.

## Start here

Use the prerequisites in [Stage E](../broad/README.md), including the
ordinary release compiler, solver and pinned Lean revision. From the root,
build the observer, check the development proofs and replay the data example.

```sh
python3 -ISB tools/contracts/broad/build.py
d=tools/contracts/service
python3 -ISB "$d/test_service.py" -v
python3 -ISB "$d/check.py" "$d/example/read.json" --propose
python3 -ISB "$d/check.py" "$d/example/read.json" "$d/example/review.json" "$d/example/trace.json"
```

To use another read contract, review the exact bytes, identity, request
order and permission model independently. Retain the approved proposal
including its trailing newline. Pass a candidate transcript separately.
Optionally supply `--evidence PATH` with the previous successful output.
The checker repeats the proof and requires identical evidence. A proposal
or digest identifies a statement. It supplies no authentication. Changing
the source policy to make an observation pass changes the claim. The
operator must protect the approved review independently.

### Wire example

[read.json](example/read.json) fixes the driver before the transcript is supplied.
[trace.json](example/trace.json) includes cancelled delivery, a zero-byte
failure, resumed delivery, EOF, exhaustion and denial in that order.

| Field | Required value |
|---|---|
| Contract | Only `version` equal to `public-read-v1`, `policy`, `fuel` and 1–32 `requests` |
| Policy | `[principal, resource, generation, invocation, sourceBytes, cap, grant]` with cap at most 256 and grant 0 or 1 |
| Request | `[principal, resource, generation, invocation, ticket, offset, limit]` |
| Transcript | Only `version` equal to `public-read-trace-v1`, `events`, `final` and `replies` |
| Event | `[request, stateAfter, reply]` with the full state and reply, at most 32 events and 32 replies |
| State | `[receivedBytes, nextTicket, remainingFuel]` starting at `[[], 0, fuel]` |
| Reply | `[tag, bytes]` with 0 denied, 1 exhausted, 2 EOF, 3 delivered, 4 cancelled or 5 failed. Only the last three permit data. |

Scalars are integers from 0 through 2³¹−1. Each byte array has at most
256 elements from 0 through 255. Input files use the bounded 64 KiB
[contract reader](../contract.py). The checker refuses duplicate or unknown
fields, nonintegral values, coercions, oversized inputs and malformed proofs.
The renderer emits only fixed syntax and type-checked numbers. User data
never selects Lean code, modules or a driver path. A valid *denial* proves
an observation about rejection. It never constitutes permission.

## Composing a checked driver

1. Define states, requests and replies. Instantiate the relational
   `Service.Interface S Q R` in [Core](Core.lean.in). A step includes the
   complete post-state. Use `Product` for two disjoint ports or a single
   shared state relation if they interact. A product step frames the
   untouched port. It cannot model aliasing between the ports.
2. Build the finite driver from `Plan.done`, `Plan.ask`, `bind` and
   `script`. A driver can branch on replies. The service caller supplies
   initialization and fixed policy. State precisely which permissions,
   balances and pending messages may be present at entry.
3. Prove the contract for every allowed interaction. `Cut` records the
   residual driver as well as the reached state. `split`, `unique` and
   `append` control suspension and continuation. `Finish` requires a
   terminal answer. `compose`, `decompose`, `safe_bind`, `invariant` and
   `prefixes` support reasoning across boundaries. A cut is between
   modeled operations. In-flight effects are visible only to the extent
   expressed by the operation's retained state and outcome.
4. Prove `Refines` for the chosen model adapter and apply `implements` or
   name the exact unproved host promise. `replay_iff` connects an executable
   step check to the relation. An accepted transcript proves one allowed
   path. `Safe` quantifies over all completing paths. Give a constructive
   path or a response premise to avoid vacuous success. `progress` assumes
   a response exists and shows existence of a finish, without deadlines.
5. For SIGIL components use the unchanged [Stage E APIs](../broad/requalification/README.md).
   Regenerate the exact statement from the source, review and compiled
   guest before adding checked lemmas. [audit.py](audit.py) exposes
   `component`, `source`, `check` and `legacy` for fixed developer tests.
   Tests supply reviewed paths, ordered fully qualified proof roots and
   checked definitions. This is a trusted repository development interface.
   Never run proof scripts supplied through a contract or evidence packet.

### Imports and outcomes

* [Read](Read.lean.in) assumes an immutable byte snapshot bound to one
  principal, resource, generation and invocation. The next ticket and
  offset must agree with the committed state. A positive limit within the
  cap is required. Denial precedes exhaustion. Funded calls debit one
  session unit even at EOF or on error. Failed and cancelled calls may
  retain a prefix. Delivered data is nonempty. `drain_stop` stops this
  driver on failure or cancellation. A custom driver can continue in the
  same session. A local zero tick limit ends the driver without an event.
  Under a productive provider with enough ticks and fuel, `eventual`
  reaches EOF. [Replay](Replay.lean.in) checks order, state and replies.
* [Storage](storage/README.md) covers key-value get, put and delete and a
  truncating file write. Charges and frame properties cover every prefix.
  [Bridge](storage/Bridge.lean.in) lifts the result to interactive cuts.
  A new request rechecks permissions and starts with the retained state.
  Lost acknowledgements describe a supervisor observation. A guest cannot
  infer successful publication from silence.
* [Actors](actor/README.md) proves unique ticket ownership and FIFO order
  across all serialized schedules, including cancellation and bounded
  restarts. Removal under a fair schedule is a separate result. Removal
  by cancellation does not imply handler success. Permissions and abstract
  tickets carry no runtime credentials.

### Read, compute a shard and publish

[Copy](example/Copy.lean.in) implements one supervisor request with the read
and storage ports. Only a delivered chunk within the size and budget bounds
can reach the put. Denial, short budget, cancellation, failure and EOF at
the read side leave the disk alone. The cursor advances on transferred
bytes even if publication never happens. A lost acknowledgement does not
trigger a retry. The example shows the next request publishing only the
remaining bytes after an interrupted read. This is a chunk service, with
no claim that the whole stream is replicated.

The supervisor computes a byte sum modulo 256. Collisions overwrite a slot.
[Shard](example/Shard.lean.in) relates this calculation to the regenerated
[SIGIL function](example/shard.source) on an initialized borrowed slice at
1024, at most 4096 bytes. Every dispatch has a corresponding guest run with
a sufficient debit. Every modeled run at this entry returns the same key,
costs length plus one and preserves memory. `published` ties the returned
value to both permissions, exact bytes and selected root. `no_dispatch`
covers all other terminal paths that did not attempt a put. The checked
supervisor is a Lean program. The correspondence assumes the Stage E
elaborator, layout, compiler and guest semantics. It does not prove a
compiled Rust supervisor, live I/O or a whole deployment.

### Historical evidence and trusted assumptions

[Legacy](Legacy.lean.in) rebuilds the relevant original M6 and M7 modules
from pinned inventories and reapplies their own hypotheses and examples.
[Match](actor/Match.lean.in) compares the exact witness projection after
each drain. Limit 0 leaves five jobs. Limit 8 takes four attempts and
exhausts after two restarts, leaving count 5, balance 0 and one queued job
with expected count 5 and one step. Limit 2 processes that job, leaving
count 6, balance 3, two restarts and an empty queue. This is a fixed
cross-check. The general safety proof is independent.

Keep the [M6](../../effects/host_replay.py) and
[M7](../../effects/actors.py) workflows and their original
pinned suites. M6's fixed KV temporary cell is historical. Its tests do
not certify today's fresh-name allocator. The model assumes exclusive,
resolved storage without unmodeled writers, aliases or identity changes.
Host decoding, versioned policy, provider honesty about bytes and effects,
scheduling, physical resources and correspondence with deployed adapters
are trusted separately. No theorem here supplies durability, exactly-once
processing, race freedom on arbitrary threads or secret-data protection.

## Validation and rollback

A positive check requires pinned Lean, full kernel acceptance, exact proof
roots and only the established axioms `propext`, `Quot.sound` and
`Classical.choice`. Each new statement is bounded by 256 KiB. Lean uses
one worker, 1536 MiB, 800000 heartbeats and 45 seconds per invocation.
A refusal, timeout or missing proof supplies no positive evidence. The
seven altered read transcripts each require a separate checked false
verdict. No result can substitute for existing runtime validation, policy,
budgets, signing, worker isolation or the fixed pilot.

Freeze the checker, development fixtures, earlier interfaces and commitments
before revealing F1–F3. New tasks may supply source, typed data, drivers,
specifications and checked lemmas using the frozen APIs. Require exact
task bindings, positive and boundary witnesses, wrong-result controls and
independent review for each. Record misses and any changes to trusted
machinery separately. Changes that accommodate a task require a fresh
replacement for blind credit. Roll back the additive service files and
their workflow steps together. No runtime migration or permission change
is needed.
