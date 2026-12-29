import WorkerProcess.Permit

namespace WorkerProcess
open Functional.Wasm hiding Bytes Request header
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue WorkerStream

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

open WorkerStartup

/-- Cover the original binding and security results, and both exact
    process traces at the installed route. No receipt or prior claim
    of session progress is a hypothesis of the delivery implication. -/
def AtProcess (d : Endpoint) (r : Binding.Record) (host : Bytes) (records : List Digest) : Prop :=
  AtStartup d r host records ∧
  ∀ (t : Approval.Context) (p : Program) (z nonce : Digest),
    (∀ img setup last c g e, Checked p.pin p.hashImage img → Installed p.os setup →
      fuel d.frozen.policy c.route = true →
      (0 < readBE t.domain.val ∧ readBE t.domain.val < 2^256) →
      last < generation d → Ready d c g e →
      (e.recheck = none ∧ e.signatureAgain = true ∧ e.finalLease = true ∧ e.onTime = true) →
      Works p d r c (expectedReply d.frozen c) →
      p.build.hash d.held.record ∈ records →
      let a := {(normal d p.build.hash (readBE t.domain.val) last c.route) with boundRecords := records}
      let w := WorkerLease.draining (readBE t.domain.val) (generation d)
      ∃ u child : Path,
        WorkerStartup.invoke a t d p z u.run w e c g nonce child.run 0 =
          .returned (expectedReply d.frozen c) ∧
        Both d p c z nonce u child (expectedReply d.frozen c)) ∧
    ∀ a (u child : Path) w e c g ns,
      (∀ frame, (inspect p child frame).cleanup.count .take ≤ 1) ∧
      ((¬Reaped p.os u.flight.wait ∨ ¬Reaped p.os child.flight.wait) →
        ∃ why, WorkerStartup.invoke a t d p z u.run w e c g nonce child.run ns = .refused why) ∧
      (∀ boot use, Allocated a e boot use →
        (use.initial.count = 4 →
          ∃ why, WorkerStartup.invoke a t d p z u.run w e c g nonce child.run ns = .refused why) ∧
        ∀ answer, WorkerStartup.invoke a t d p z u.run w e c g nonce child.run ns = .returned answer →
          boot.Held ∧ use.Held) ∧
      ∀ allow answer, a.boundRecords = records → Authentic a t d p host allow →
        w.Recorded (readBE t.domain.val) (generation d) →
        WorkerStartup.invoke a t d p z u.run w e c g nonce child.run ns = .returned answer →
        let actual := {c with route := a.op.route}
        Both d p actual z nonce u child answer ∧
        p.build.hash d.held.record ∈ records ∧ Live a t d p z u.run host allow ∧
        WorkerLease.Protected d w (readBE t.domain.val) ∧
        Delivered d r actual g (WorkerLease.gate t d w e) (session d actual p nonce child.run)
          ns answer (signed t d p host) allow ∧ stages d actual p nonce child.run answer ∧
        p.hashImage (collect child.image.chunks) = (signed t d p host).worker ∧
        allow (signed t d p host) d.frozen.policy d.frozen.digests

theorem at_process {d : Endpoint} {r : Binding.Record} {host : Bytes}
    (bound : Bound d r host) (records : List Digest) : AtProcess d r host records := by
  have prior := at_startup bound records
  refine ⟨prior,fun t p z nonce => ⟨?_,?_⟩⟩
  · intro img setup last c g e
    exact attainable_both bound records z nonce
  · intro a u child w e c g ns
    refine ⟨single_take p child, no_delivery (u := u) (child := child),?_,?_⟩
    · intro boot use observations
      exact ⟨full_refuses observations, fun _ => allocated observations⟩
    intro allow answer pins trust recorded ok
    exact ⟨processes (u := u) (child := child) ok,
      (prior.2 t p z nonce).2.2.2.2 a u.run w e c g child.run ns answer allow pins trust recorded ok⟩

end WorkerProcess
