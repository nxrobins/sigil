import WorkerReply.Boundary

namespace WorkerReply
open Functional.Wasm hiding Bytes Request
open Functional.Wasm.Admission Functional.Wasm.Review

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

open Deployment
variable {α : Type} [DecidableEq α]

omit [DecidableEq α] in
/-- The child never echoes a snapshot. Erase this ghost comparison only
    when successful transports come from the correctly checked child. -/
theorem erase_fresh {d : Publication α} {c : Call} {o : Observation α}
    (trust : ∀ wire, Received (sent d c o) o.events wire → o.fresh = some d.held) :
    observe d c o = observe d c {o with fresh := some d.held} := by
  unfold observe
  change _ = ((match result d c o with
    | .failed => .failed []
    | .deadline => .deadline
    | .received wire => .frame (some d.held) (decode (tag d c o) wire)
    ) : Exchange α)
  cases h : result d c o with
  | failed | deadline => rfl
  | received wire => simp [trust wire ((transport_iff ..).mp h)]

/-- After both authorizations and final lease, an ill-formed message
    and a decoded but incorrect answer have the same public refusal.
    Their ghost checkpoints may differ. -/
def verdict (a : Reply) (e : Conditions) (matchReply : Bool) : Admission.Decision :=
  if !e.finalLease then .refused .assumptions
  else if let some why := e.recheck then .refused why
  else if !e.signatureAgain || !matchReply then .refused .rejected
  else if !e.onTime then .refused .assumptions
  else .returned a

theorem compare_iff (d : Publication α) (c : Call) (e : Conditions) (actual : Option Reply) :
    let x : Exchange α := .frame (some d.held) actual
    (settle d.frozen c e x (receive d.held e x)).decision =
      verdict (expectedReply d.frozen c) e (decide (actual = some (expectedReply d.frozen c))) := by
  have fresh := (same_iff d.held _).mpr rfl
  cases chk : e.recheck with
  | some why =>
    simp [receive,fresh,chk,verdict,settle]
    split <;> simp_all
  | none =>
    cases actual with
    | none =>
      simp [receive,fresh,chk,verdict,settle]
      split_ifs <;> simp_all
    | some a =>
      by_cases agree : a = expectedReply d.frozen c <;>
        simp [receive,fresh,chk,verdict,settle,agree] <;>
        split_ifs <;> simp_all

theorem compared {d : Publication α} {c : Call} {e : Conditions} {g : Grants}
    (begun : Ready d c g e) {o : Observation α} {wire}
    (got : result d c o = .received wire) (fresh : o.fresh = some d.held) :
    (decideCall d c g e o).decision = verdict (expectedReply d.frozen c) e
      (decide (decode (tag d c o) wire = some (expectedReply d.frozen c))) := by
  simp only [decideCall,observe,got,fresh,Admission.run,begun.1,begun.2]
  exact compare_iff d c e _

/-- Two clocks may lead to the same transport class by different
    schedules. After a fresh receive, only equality to the canonical
    expected message has to agree. Nonces may differ. -/
inductive Coupled (d : Publication α) (c : Call) (x y : Observation α) : Prop where
  | failed : result d c x = .failed → result d c y = .failed → Coupled d c x y
  | deadline : result d c x = .deadline → result d c y = .deadline → Coupled d c x y
  | stale {u v} : result d c x = .received u → result d c y = .received v →
      x.fresh ≠ some d.held → y.fresh ≠ some d.held → Coupled d c x y
  | clean {u v} : result d c x = .received u → result d c y = .received v →
      x.fresh = some d.held → y.fresh = some d.held →
      (u = reply (tag d c x) (expectedReply d.frozen c) ↔
       v = reply (tag d c y) (expectedReply d.frozen c)) → Coupled d c x y

theorem decision_eq {d : Publication α} {c : Call} {x y : Observation α}
    {g h : Grants} (grants : g = [] ↔ h = []) (pair : Coupled d c x y) (e : Conditions) :
    (decideCall d c g e x).decision = (decideCall d c h e y).decision := by
  by_cases grant : g = []
  · rw [grant,grants.mp grant]
    by_cases go : Ready d c [] e
    · cases pair with
      | failed l r | deadline l r => simp [decideCall,observe,l,r]
      | stale l r fx fy =>
        apply congrArg Trace.decision
        apply low e Iff.rfl
        simp only [observe,l,r]
        exact .stale _ _ fx fy
      | clean l r fx fy eq =>
        rw [compared go l fx,compared go r fy]
        simp only [decide_eq_decide.mpr (show
          decode (tag d c x) _ = some (expectedReply d.frozen c) ↔
          decode (tag d c y) _ = some (expectedReply d.frozen c) from
            (decode_iff ..).trans ((and_congr_right fun _ => eq).trans (decode_iff ..).symm))]
    · unfold Ready at go
      unfold decideCall Admission.run
      cases start : beginCall d.frozen c [] e with
      | some p => cases p; rfl
      | none =>
        cases prep : prepare e with
        | none => exact False.elim (go ⟨start,prep⟩)
        | some p => cases p; rfl
  · exact congrArg Trace.decision ((no_grants d c g e _ grant).2.trans
      (no_grants d c h e _ (mt grants.mpr grant)).2.symm)
structure Round (α : Type) where
  call : Call
  grants : Grants
  env : Conditions
  worker : Observation α

def sample (d : Publication α) (r : Round α) : Sample α :=
  ⟨r.call,r.grants,r.env,observe d r.call r.worker⟩

def visible (d : Publication α) (live : Bool) (rounds : List (Round α)) :=
  let actual := series d live (rounds.map (sample d))
  (actual.1.map Trace.decision,actual.2)

inductive Aligned (d : Publication α) : List (Round α) → List (Round α) → Prop where
  | nil : Aligned d [] []
  | cons {c e g h x y left right} : (g = [] ↔ h = []) → Coupled d c x y →
      Aligned d left right → Aligned d (⟨c,g,e,x⟩ :: left) (⟨c,h,e,y⟩ :: right)

theorem visible_eq {d : Publication α} {left right} (pair : Aligned d left right) (live : Bool) :
    visible d live left = visible d live right := by
  induction pair generalizing live with
  | nil => rfl
  | @cons c e g h x y left right grants coupled _ ih =>
    have first := decision_eq grants coupled (effective live e)
    have latch : Admission.next d.frozen live c g e = Admission.next d.frozen live c h e := by
      unfold Admission.next
      by_cases hg : g = []
      · rw [hg,grants.mp hg]
      · have hh := mt grants.mpr hg
        simp [beginCall,preflight,hg,hh]
    have rest := ih (Admission.next d.frozen live c h e)
    unfold decideCall at first
    simp only [visible,List.map_cons,sample,series,first,latch,Prod.mk.injEq] at rest ⊢
    exact ⟨congrArg _ rest.1,rest.2⟩

theorem lost {d : Publication α} {a : Round α} (tail : List (Round α))
    (begun : beginCall d.frozen a.call a.grants (effective true a.env) = none)
    (loss : a.env.finalLease = false) :
    (visible d true (a :: tail)).2 = false ∧
    ∀ decision ∈ (visible d true (a :: tail)).1, ∃ reason, decision = .refused reason := by
  have failure := lease_loss d (sample d a) (tail.map (sample d)) begun loss
  refine ⟨failure.1,?_⟩
  intro choice member
  obtain ⟨trace,mem,rfl⟩ := List.mem_map.mp member
  exact failure.2 trace mem

end WorkerReply
