import WorkerLease.Positive

namespace WorkerLease
open Functional.Wasm hiding Bytes Request header
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue
open WorkerStream

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Service coverage follows a valid same-contract policy through a
    new installation. The digest vector is checked at the worker and
    approval boundaries, never accepted on its length alone. -/
def AtSlot (original : Endpoint) (r : Binding.Record) (host : Bytes) : Prop :=
  Bound original r host ∧
  ∀ (policy : Policy) (seals : Bytes), policy.required = original.frozen.policy.required →
    policy.Valid → seals.length = 160 →
    let d := rebind original policy seals
    Bound d r host ∧ ∀ (t : Approval.Context) (p : Program) (last : Nat) (c : Call)
      (g : Grants) (e : Conditions) (z : Digest),
    ((0 < readBE t.domain.val ∧ readBE t.domain.val < 2^256) → last < generation d →
      ∀ img setup, Checked p.pin p.hashImage img → Installed p.os setup →
      Ready d c g e →
      (e.recheck = none ∧ e.signatureAgain = true ∧ e.finalLease = true ∧ e.onTime = true) →
      Works p d r c (expectedReply d.frozen c) →
      let w := draining (readBE t.domain.val) (generation d)
      Opened d p last ∧ w.Recorded (readBE t.domain.val) (generation d) ∧
      w.out.mode = .retiring ∧ replay w.out [.leave 0,.clear] = some {mode := .cleared} ∧
      ∃ u, verdict d t w e p c g z u 0 = .returned (expectedReply d.frozen c)) ∧
    ∀ (w : Window) u ns a allow, Opened d p last → w.Recorded (readBE t.domain.val) (generation d) →
      (e.signature = true → e.signatureAgain = true →
        Approval.endorsed allow (Approval.message (context t p) d.frozen.policy d.frozen.digests)) →
      verdict d t w e p c g z u ns = .returned a →
      Protected d w (readBE t.domain.val) ∧
      Delivered d r c g (gate t d w e) (session d c p z u) ns a (context t p) allow ∧
      stages d c p z u a ∧ p.hashImage (collect u.image.chunks) = (context t p).worker ∧
      allow (context t p) d.frozen.policy d.frozen.digests

theorem for_slot {d : Endpoint} {r : Binding.Record} {host : Bytes}
    (bound : Bound d r host) : AtSlot d r host := by
  refine ⟨bound,?_⟩
  intro policy seals ct valid size
  have subject := same_subject bound ct valid size
  refine ⟨subject,?_⟩
  intro t p last c g e z
  constructor
  · intro range newer img setup ok ready
    exact completion subject z range newer ok ready
  · intro w u ns a allow opened recorded auth ok
    exact WorkerLease.delivered subject opened recorded auth ok

end WorkerLease
