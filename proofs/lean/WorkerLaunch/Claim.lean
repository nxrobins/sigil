import WorkerLaunch.Admission

namespace WorkerLaunch
open Functional.Wasm hiding Bytes Request header invoke
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue WorkerStream WorkerProcess
open WorkerStartup

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def immediateTry (u : Path) : AttemptLog :=
  ⟨[],.free u.image.launchTime u.image.launchTime⟩

/-- An uncontended witness at the existing launch sample. The converse
    holds for every observed wait history. No fairness is assumed. -/
theorem attainable (a t d p z) (u : Path) (w e c g nonce) (child : Path) (ns answer) :
    (∃ x y, WorkerStartup.invoke a t d p z (guarded x u).run w e c g nonce
        (guarded y child).run ns = .returned answer) ↔
    WorkerStartup.invoke a t d p z u.run w e c g nonce child.run ns = .returned answer := by
  constructor
  · rintro ⟨_,_,ok⟩
    exact (returns_iff.mp ok).2.2
  · intro ok
    obtain ⟨installed,call⟩ := invocation_bytes ok
    have i := ((exchange_iff ..).mp (installation installed)).1.image
    have j := ((exchange_iff ..).mp call).1.image
    exact ⟨immediateTry u,immediateTry child,returns_iff.mpr
      ⟨(timely_iff ..).mp (available _ i.2.2.2.2.2.2.2.1),
       (timely_iff ..).mp (available _ j.2.2.2.2.2.2.2.1),ok⟩⟩

/-- Preserve both the earlier sender claim and the authenticated
    admission result for a guarded invocation. The serial history records
    ownership only between entry and command destruction. -/
def AtLaunch (d : Endpoint) (r : Binding.Record) (host : Bytes) (records : List Digest) : Prop :=
  WorkerSend.AtSend d r host records ∧
  (∀ lo xs, check lo xs .waiting = .pending → xs.length ≤ 10000) ∧
  (∀ i j xs ys zs h, replay none (xs ++ [.entered i] ++ ys ++ [.entered j] ++ zs) =
    some h → Mark.closed i ∈ ys) ∧
  (∀ x u, test x u ≠ .acquired → ∀ p frame,
    (inspect p (guarded x u) frame).cleanup = [] ∧
    (inspect p (guarded x u) frame).queries = []) ∧
  ∀ (a : Entry) t (p : Program) z (u : Path) w e (c : Call) g nonce (child : Path) ns,
    let actual := {c with route := a.op.route}
    let run := fun x y => WorkerStartup.invoke a t d p z (guarded x u).run w e c g nonce
      (guarded y child).run ns
    let old := WorkerStartup.invoke a t d p z u.run w e c g nonce child.run ns
    (∀ answer, (∃ x y, run x y = .returned answer) ↔ old = .returned answer) ∧
    ∀ x y, ((¬Timely x u ∨ ¬Timely y child) → ∃ why, run x y = .refused why) ∧
    ∀ answer, (run x y = .returned answer ↔ Timely x u ∧ Timely y child ∧
        old = .returned answer) ∧
      (run x y = .returned answer →
        WorkerSend.Pair d p actual z nonce u child answer ∧
        (∀ boot use, Allocated a e boot use → boot.Held ∧ use.Held) ∧
        ∀ allow, a.boundRecords = records → Authentic a t d p host allow →
          w.Recorded (readBE t.domain.val) (generation d) →
          p.build.hash d.held.record ∈ records ∧ Live a t d p z u.run host allow ∧
          WorkerLease.Protected d w (readBE t.domain.val) ∧
          Delivered d r actual g (WorkerLease.gate t d w e) (session d actual p nonce child.run)
            ns answer (signed t d p host) allow ∧ stages d actual p nonce child.run answer ∧
          p.hashImage (collect child.image.chunks) = (signed t d p host).worker ∧
          allow (signed t d p host) d.frozen.policy d.frozen.digests)

theorem at_launch {d : Endpoint} {r : Binding.Record} {host : Bytes}
    (bound : Bound d r host) (records : List Digest) : AtLaunch d r host records := by
  refine ⟨WorkerSend.at_send bound records,fun _ _ => finite_prefix,
    fun _ _ _ _ _ _ => exclusive,fun _ _ => no_child,?_⟩
  intro a t p z u w e c g nonce child ns
  refine ⟨fun _ => attainable ..,fun x y => ⟨fun bad => refused bad ..,fun answer => ⟨returns_iff,?_⟩⟩⟩
  intro ok
  have old := (returns_iff.mp ok).2.2
  refine ⟨(WorkerSend.pair_iff ..).mpr (processes (u := u) (child := child) old),
     fun _ _ alloc => allocated alloc old,?_⟩
  intro allow pins trust recorded
  exact ((at_process bound records).2 t p z nonce).2 a u child w e c g ns |>.2.2.2
    allow answer pins trust recorded old |>.2

end WorkerLaunch
