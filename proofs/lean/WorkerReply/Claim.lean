import WorkerReply.Public

namespace WorkerReply
open Functional.Wasm hiding Bytes Request
open Functional.Wasm.Admission Functional.Wasm.Review

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

open Deployment Catalogue

/-- Specialize the transport, lifecycle and conjunction to the same
    record for each compiled subject. All timing values are observations,
    including the last delivery clock, after comparison. -/
def timed (e : Conditions) (elapsed : Nat) : Conditions :=
  { e with onTime := decide (elapsed < wall) }

def ForRecord (ct : Contract) (bytes host : Bytes) (r : Binding.Record) : Prop :=
  Admission.AtRecord ct bytes host r ∧
  ∀ {α : Type} [DecidableEq α] (d : Publication α),
    d.frozen.policy.required = ct → d.held.record = bytes →
    d.frozen.name = r.name → d.frozen.text = r.text → d.held.sections = r.sections →
    (∀ left right, Aligned d left right → ∀ live, visible d live left = visible d live right) ∧
    (∀ a tail, beginCall d.frozen a.call a.grants (effective true a.env) = none →
      a.env.finalLease = false → (visible d true (a :: tail)).2 = false ∧
      ∀ choice ∈ (visible d true (a :: tail)).1, ∃ reason, choice = .refused reason) ∧
    ∀ q last i (t : Approval.Context),
      Restart.History (readBE t.domain.val) (.offline last) q → holds d i q →
      ∀ (allow : Approval.Allowed) c g (e : Conditions) (o : Observation α) elapsed a,
        Bounded d o.link →
        (e.signature = true → e.signatureAgain = true →
          Approval.endorsed allow (Approval.message t d.frozen.policy d.frozen.digests)) →
        (decideCall d c g (timed e elapsed) o).decision = .returned a →
        g = [] ∧ PresentedExactly d.frozen c ∧ Fits (request d c o.link) ∧ Exact d c o a ∧
        e.finalLease = true ∧ elapsed < 10000000000 ∧ a = expectedReply d.frozen c ∧
        ∃ p analysis s, Binding.Raw r p analysis ∧ contract s = ct ∧
          Security.ModelSecurity s r.sections ∧ allow t d.frozen.policy d.frozen.digests ∧
          shown d.frozen c = d.frozen.original ∧ Agrees s c a ∧
          Completion s r.sections (freshRequest r.sections.inner.data.toList) c.input c.budget

theorem linked {ct bytes host r} (proof : Binding.Certified ct bytes host r) :
    ForRecord ct bytes host r := by
  refine ⟨for_record proof,?_⟩
  intro α inst d eq record name text sections
  subst ct bytes
  refine ⟨fun _ _ => visible_eq,fun _ tail => lost tail,?_⟩
  intro q last i t path owns allow c g e o elapsed a sizes trust ok
  obtain ⟨ng,present,fits,wire,lease,time,answer,witness⟩ :=
    secured (e := timed e elapsed) (allow := allow) path owns proof name text sections sizes trust ok
  exact ⟨ng,present,fits,wire,lease,of_decide_eq_true time,answer,witness⟩
end WorkerReply
