import WorkerStartup.Agreement

namespace WorkerStartup
open Functional.Wasm hiding Bytes Request header
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue WorkerStream

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-- Require the deployed record list for delivery. Keep approval and
    successful call observations separate from healthy examples. -/
def AtStartup (d : Endpoint) (r : Binding.Record) (host : Bytes)
    (records : List Digest) : Prop :=
  WorkerLease.AtSlot d r host ∧
  ∀ (t : Approval.Context) (p : Program) (z nonce : Digest),
    (let m := signed t d p host
     m.provider = p.build.hash r.host ∧ m.name = p.build.hash r.name ∧
     m.source = p.build.hash r.text ∧ m.certificate = p.build.hash d.held.evidence ∧
     m.target = target p.os ∧ m.worker = p.pin) ∧
    (∀ a u v, classOf (replyTo d p z u) = classOf (replyTo d p nonce v) →
      run a t d p z u = run a t d p nonce v) ∧
    (∀ a u f, (run a t d p z u).error = some f →
      "issue" ∉ (run a t d p z u).events ∧
      ∀ w e c g child ns, invoke a t d p z u w e c g nonce child ns = .refused f.code) ∧
    (∀ last img setup c g e, Checked p.pin p.hashImage img → Installed p.os setup →
      fuel d.frozen.policy c.route = true →
      (0 < readBE t.domain.val ∧ readBE t.domain.val < 2^256) →
      last < generation d → Ready d c g e →
      (e.recheck = none ∧ e.signatureAgain = true ∧ e.finalLease = true ∧ e.onTime = true) →
      Works p d r c (expectedReply d.frozen c) →
      p.build.hash d.held.record ∈ records →
      let a := {(normal d p.build.hash (readBE t.domain.val) last c.route) with
        boundRecords := records}
      let w := WorkerLease.draining (readBE t.domain.val) (generation d)
      ∃ u child, (run a t d p z u).error = none ∧
        w.Recorded (readBE t.domain.val) (generation d) ∧
        invoke a t d p z u w e c g nonce child 0 = .returned (expectedReply d.frozen c)) ∧
    ∀ a u (w : WorkerLease.Window) e c g child ns answer allow,
      a.boundRecords = records → Authentic a t d p host allow →
      w.Recorded (readBE t.domain.val) (generation d) →
      invoke a t d p z u w e c g nonce child ns = .returned answer →
      let actual := {c with route := a.op.route}
      p.build.hash d.held.record ∈ records ∧ Live a t d p z u host allow ∧
      WorkerLease.Protected d w (readBE t.domain.val) ∧
      Delivered d r actual g (WorkerLease.gate t d w e) (session d actual p nonce child)
        ns answer (signed t d p host) allow ∧ stages d actual p nonce child answer ∧
      p.hashImage (collect child.image.chunks) = (signed t d p host).worker ∧
      allow (signed t d p host) d.frozen.policy d.frozen.digests

theorem at_startup {d : Endpoint} {r : Binding.Record} {host : Bytes}
    (bound : Bound d r host) (records : List Digest) : AtStartup d r host records := by
  refine ⟨WorkerLease.for_slot bound,?_⟩
  intro t p z nonce
  refine ⟨signed_fields bound t p,?_,?_,?_,?_⟩
  · intro a u v pair
    exact same_trace bound pair a t
  · intro a u f fail
    exact ⟨fun mem => by rw [(issued ..).mp mem] at fail; contradiction,
      fun w e c g child ns => no_fallback fail w e c g nonce child ns⟩
  · intro last img setup c g e check resources enough range newer ready rest works mem a w
    obtain ⟨u,child,started,events,answer⟩ :=
      example_call bound z nonce check resources enough range newer ready rest works
    have current : (run a t d p z u).error = none := by
      obtain ⟨op,read,launch,_,time⟩ := (run_iff ..).mp started
      exact (run_iff ..).mpr ⟨op,read,launch,mem,time⟩
    refine ⟨u,child,current,events,?_⟩
    unfold invoke at answer ⊢
    rw [started] at answer
    rw [current]
    exact answer
  · intro a u w e c g child ns answer allow pins trust events ok
    have all := delivered bound trust events ok
    exact ⟨pins ▸ all.1.listed,all⟩

end WorkerStartup
