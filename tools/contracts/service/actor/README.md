# Serialized actor contracts

Stage F supplies an offline model for public tickets. The coordinator serializes every request, including requests from different producers. A handler runs to its next modeled outcome in one step. No runtime route consumes these proofs. The production checker, permission checks, budgets, worker lifecycle and M5 admission rules remain independent.

## Using the model

In [Actors.lean.in](Actors.lean.in), instantiate `ServiceActors.Policy α σ` with a ticket payload type `α`, handler state `σ`, fixed issuance table, request permissions, mailbox capacity, restart budget, initial and reset states, and a total handler. The handler returns the state after its writes and a fault flag. Use `start p` or prove `Valid p s` for a supplied initial state. The model requires decidable payload equality. Transcript checking also requires decidable state equality.

* `step p s r` checks permission on every request. A denied request leaves every field unchanged. An authorized request can still fail validation.
* A ticket ID identifies a single issued sender and payload. Acceptance moves that ID from the producer to the queue. An attempt or an authorized cancellation by the head ticket's sender moves it to the retired list. Reposting an accepted ID fails even after cancellation, failure, reset or resumption. The model tracks linearity per ID. Two separately issued IDs can carry equal payloads.
* A pump takes the head before running the handler. A failed attempt records the dirty value. With restart budget left it resets the handler and increments the restart count. Otherwise it retains the dirty value and pauses pumping. An explicit granted resume clears only the pause. The queue, consumed IDs and restart count survive. Posts and head cancellations remain possible during a pause.
* `run p s rs` returns a final state and one reply per request. For interactive drivers, use [Bridge.lean.in](Bridge.lean.in) with [Core.lean.in](../Core.lean.in). Supply `interface p` to `Service.Cut`, or `check p` to `Service.replay`. Replay compares both the reply and the full post-state for every step. A cut binds the residual driver and state. Compose adjacent cuts using `Service.append`, or combine disjoint interfaces using `Service.Product`.

## Proof boundaries

| Obligation | Roots in `ServiceActors` | Development checks |
| --- | --- | --- |
| Linear ownership, authorized acceptance, FIFO order and capacity under every finite interleaving from a valid state | `all_schedules`, `safety`, `compose`, `transfer`, `no_reuse`, `denial` | `development` runs two producer orders. `refusals` covers changed sender or payload, denied post, duplicate ID and full queue. |
| Head cancellation, bounded reset, failure after writes and continuation | `cancellation`, `restart`, `fault_retains`, `resume_retains` | `refusals` checks wrong owner, wrong head, reuse of a cancelled or faulted ID, denied resume and paused pump. |
| Every reactive driver prefix agrees with the corresponding serialized run | `responds`, `linearize`, `cut_safe`, `checked`, `replay_safe`, `reject_forged` | `Controls.actual_checked` accepts a fault. `Controls.declined` rejects a substituted success, a rolled-back post-state and an altered actor. |
| Progress under a request-only scheduling assumption | `progress`, `eventual` | `Controls.fair` proves an infinite alternating supervisor schedule is fair. `refusals` shows denied resumes and pumps on a paused queue need not earn progress. |
| Fixed M7 example projection | `BatchExample.boot_valid`, `interrupted`, `continued` | [Examples.lean.in](Examples.lean.in) checks the two restart outcomes and remaining state against the published example. |

The FIFO equation says the initial queue followed by all accepted tickets equals the removed sequence followed by the final queue. The retired list grows by precisely the removed sequence. Every finite prefix has this property without a fairness premise.

For progress, an initially active worker earns one opportunity on its first granted pump. A granted resume enables one further counted pump, even when the worker was already active. Multiple consecutive resumes do not accumulate credit. This conservative count depends only on requests, policy and initial readiness. `Fair` requires arbitrarily many such opportunities in every suffix for either starting readiness. Under this assumption every initially queued ticket eventually leaves the queue through an attempt or cancellation. Success, deadlines and fairness of submission are outside the theorem.

## M7 comparison

[The original witness](../../../../proofs/lean/ActorBatches/Witness.lean) has a deferred job, four submissions and three drain limits. The independent example expands each drain into individual attempts. A new drain after the unrecovered fault includes an explicit model resume. These are model labels, not new runtime imports.

| Limit | Attempts | Count | Balance | Restarts | Remaining jobs |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 0 | 3 | 0 | 0 | 5 |
| 8 | 4 | 5 | 0 | 2 | 1 |
| 2 | 1 | 6 | 3 | 2 | 0 |

The fourth attempt of the interrupted drain has already consumed its ticket. Its writes remain, and the next drain handles only the ticket with payload `(5, 1)`. The generic fault flag combines stale and exhausted outcomes. The original M7 theorem separately identifies exhaustion and checks the aggregate API response. This example compares selected observations only. See [M7 replay](../../../effects/actors.py) for the separate historical model and current probe procedure.

## Assumptions and replay

Runtime owners must justify principal authentication, issuance, permission decisions, serialization, atomic handler outcomes, reset semantics and retained state before applying these results to any adapter. Formal methods owners maintain the transition definitions, proof roots and [controls](Controls.lean.in). `responds` relates a Lean function to its own graph. It supplies no implementation proof for Rust, Wasm or a scheduler. The unbounded ghost history and complete public traces are for proof only. No private values, physical storage, real cancellation races, arbitrary threads, durable recovery or exactly-once processing are covered. The model does not validate SIGIL capability representations or change any authorization decision.

From the repository root, check the standalone development bundle offline with the pinned Lean toolchain.

```sh
cd proofs/lean
base=../../tools/contracts/service
(
  cat "$base/Core.lean.in" &&
  sed '1d' "$base/actor/Actors.lean.in" &&
  cat "$base/actor/Bridge.lean.in" "$base/actor/Examples.lean.in" "$base/actor/Controls.lean.in"
) | lean --stdin -t0 -j1 -M1536 -DmaxHeartbeats=800000 -DwarningAsError=true
```

The first line removed by `sed` is the duplicate `import Std`. The 26 actor roots print their axiom dependencies. A failed proof or absent root leaves the corresponding claim unverified.
