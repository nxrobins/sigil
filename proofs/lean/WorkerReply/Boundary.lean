import WorkerReply.Request
import WorkerReply.Transport

namespace WorkerReply
open Functional.Wasm hiding Bytes Request
open Functional.Wasm.Admission Functional.Wasm.Review

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

open Deployment
variable {α : Type}

structure Observation (α : Type) where
  link : Link α
  events : Start
  fresh : Option (Snapshot α)

def sent (d : Publication α) (c : Call) (o : Observation α) : Bytes :=
  frame (request d c o.link)

def tag (d : Publication α) (c : Call) (o : Observation α) : Digest :=
  o.link.hash (sent d c o)

def result (d : Publication α) (c : Call) (o : Observation α) : Outcome :=
  transport (sent d c o) o.events

/-- Freshness is a ghost observation about the trusted child. It is
    never deserialized from the wire or inferred from the digest. -/
def observe (d : Publication α) (c : Call) (o : Observation α) : Exchange α :=
  match result d c o with
  | .failed => .failed []
  | .deadline => .deadline
  | .received wire => .frame o.fresh (decode (tag d c o) wire)

def Exact (d : Publication α) (c : Call) (o : Observation α) (a : Reply) : Prop :=
  o.fresh = some d.held ∧ valid a ∧ Received (sent d c o) o.events (reply (tag d c o) a)

theorem observed (d : Publication α) (c : Call) (o : Observation α) (a : Reply) :
    observe d c o = .frame (some d.held) (some a) ↔ Exact d c o a := by
  unfold observe Exact result
  rw [← transport_iff]
  cases transport (sent d c o) o.events <;> simp [decode_iff]

variable [DecidableEq α]

def decideCall (d : Publication α) (c : Call) (g : Grants) (e : Conditions) (o : Observation α) :=
  Admission.run d c g e (observe d c o)

theorem accepted (d : Publication α) (c : Call) (g : Grants) (e : Conditions)
    (o : Observation α) (a : Reply) :
    (decideCall d c g e o).decision = .returned a ↔
    Ready d c g e ∧ Exact d c o a ∧ e.recheck = none ∧ e.signatureAgain = true ∧
      e.finalLease = true ∧ a = expectedReply d.frozen c ∧ e.onTime = true := by
  rw [decideCall,success,observed]

theorem refused {d : Publication α} {c : Call} {o : Observation α}
    (bad : ¬Exact d c o (expectedReply d.frozen c)) (g : Grants) (e : Conditions) :
    ∃ reason, (decideCall d c g e o).decision = .refused reason := by
  cases eq : (decideCall d c g e o).decision with
  | refused reason => exact ⟨_,rfl⟩
  | returned a =>
    obtain ⟨_,ok,_,_,_,rfl,_⟩ := (accepted ..).mp eq
    exact False.elim (bad ok)

omit [DecidableEq α] in
theorem expected_valid {d : Publication α} {c : Call} (size : c.input.size ≤ 4096) :
    valid (expectedReply d.frozen c) := by
  unfold valid expectedReply
  have bound := Functional.Pilot.firstLF_bound c.input
  cases d.frozen.policy.required <;>
    simp [Catalogue.cost,Catalogue.output,Functional.Pilot.firstLine,Functional.Pilot.resultSize,
      Functional.Pilot.cost] <;> omega

/-- Arbitrary successful segmentation and retries. A single timely read
    followed by EOF and clean exit is one such witness. -/
theorem honest {d : Publication α} {c : Call} {g : Grants} {e : Conditions}
    {o : Observation α} {r : Reads}
    (ok : d.frozen.Valid) (sizes : Bounded d o.link) (begun : Ready d c g e)
    (checks : e.recheck = none ∧ e.signatureAgain = true ∧ e.finalLease = true ∧ e.onTime = true)
    (fresh : o.fresh = some d.held) (sentOk : o.events = .sent r) (clean : Finished r r.parts)
    (wire : collect r.parts = reply (tag d c o) (expectedReply d.frozen c)) :
    (decideCall d c g e o).decision = .returned (expectedReply d.frozen c) := by
  have fits := ready_size ok sizes begun
  have limit : c.input.size ≤ 4096 := by simpa [request] using fits.2.2.2.2.2.2
  have v := expected_valid (d := d) limit
  refine (accepted ..).mpr ⟨begun,⟨fresh,v,frame_size fits,r,sentOk,clean,wire.symm,?_⟩,
    checks.1,checks.2.1,checks.2.2.1,rfl,checks.2.2.2⟩
  rw [reply_length]
  have := v.2
  omega

open Catalogue

theorem secured {q : Deployment.State α} {last i} {d : Publication α} {t : Approval.Context}
    (path : Restart.History (readBE t.domain.val) (.offline last) q)
    (owns : holds d i q) {r : Binding.Record} {host : Bytes}
    (evidence : Binding.Certified d.frozen.policy.required d.held.record host r)
    (name : d.frozen.name = r.name) (text : d.frozen.text = r.text)
    (parts : d.held.sections = r.sections)
    {allow : Approval.Allowed} {c g} {e : Conditions} {o : Observation α} {a}
    (sizes : Bounded d o.link)
    (trusted : e.signature = true → e.signatureAgain = true →
      Approval.endorsed allow (Approval.message t d.frozen.policy d.frozen.digests))
    (ok : (decideCall d c g e o).decision = .returned a) :
    g = [] ∧ PresentedExactly d.frozen c ∧ Fits (request d c o.link) ∧ Exact d c o a ∧
    e.finalLease = true ∧ e.onTime = true ∧ a = expectedReply d.frozen c ∧
    ∃ p analysis s, Binding.Raw r p analysis ∧ contract s = d.frozen.policy.required ∧
      Security.ModelSecurity s r.sections ∧ allow t d.frozen.policy d.frozen.digests ∧
      shown d.frozen c = d.frozen.original ∧ Agrees s c a ∧
      Completion s r.sections (freshRequest r.sections.inner.data.toList) c.input c.budget := by
  obtain ⟨ng,pr,eq,lease,clock,out,witness⟩ :=
    delivered path owns evidence name text parts trusted ok
  have fits := ready_size (Restart.reader path owns).valid.1 sizes ((accepted ..).mp ok).1
  exact ⟨ng,pr,fits,(observed ..).mp eq,lease,clock,out,witness⟩
end WorkerReply
