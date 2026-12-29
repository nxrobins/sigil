import StreamBudget.Meter
import StreamBudget.Tight

namespace StreamBudget
open StreamLine

/-- At exhaustion the read is committed but the guest has no answer.
    Do not expose the offer of the hypothetical fully funded run. -/
inductive Result where
  | normal (s : State)
  | exhausted
  deriving Repr, DecidableEq

structure Receipt where
  log : Log
  result : Result
  deriving Repr, DecidableEq

def finish (r : Log) (s : State) : Receipt :=
  ⟨r,if r.exhausted then .exhausted else .normal s⟩

/-- Proposed events are inert data. Check their entire protocol and
    grants first, then run guests only on the affordable prefix and its
    first unpaid commit. The unexecuted suffix is never reported. -/
def inspect (i : Image) (engine : Engine) (p : Policy) (b : Nat)
    (proposal : List Event) : Option Receipt := do
  guard (checked i = true ∧ b < 2^64)
  let s ← replay p proposal
  let r ← meter (invoke i engine) b proposal
  return finish r s

/-- For an actual history, require exactly the supplied events. A caller
    cannot extend an exhausted history with even a settlement reply. -/
def verify (i : Image) (engine : Engine) (p : Policy) (b : Nat)
    (es : List Event) (r : Receipt) :=
  decide (inspect i engine p b es = some r ∧ r.log.events = es)

variable {i : Image} {p : Policy} {b : Nat} {es : List Event} {r : Receipt}
  {engine : Engine} {s : State}

theorem observed :
    inspect i engine p b es = some r ↔
      checked i = true ∧ b < 2^64 ∧ ∃ s, replay p es = some s ∧
        r = finish (ledger b (cut b es)) s := by
  by_cases valid : checked i = true ∧ b < 2^64
  · cases replayed : replay p es with
    | none => simp [inspect,replayed,guard,valid]
    | some t =>
      have result := measured valid.1 engine b (bounded replayed)
      simp [inspect,replayed,guard,valid.1,valid.2,result,eq_comm]
  · have no : inspect i engine p b es = none := by simp [inspect,guard,valid]
    rw [no]; exact ⟨by intro h;contradiction,fun h => False.elim (valid ⟨h.1,h.2.1⟩)⟩

theorem accepted :
    verify i engine p b es r = true ↔
      checked i = true ∧ b < 2^64 ∧ cut b es = es ∧
      ∃ s, replay p es = some s ∧ r = finish (ledger b es) s := by
  rw [verify,decide_eq_true_eq,observed]
  constructor
  · rintro ⟨⟨chk,word,t,run,rfl⟩,eq⟩
    change cut b es = es at eq
    exact ⟨chk,word,eq,t,run,by rw [eq]⟩
  · rintro ⟨chk,word,eq,t,run,rfl⟩
    exact ⟨⟨chk,word,t,run,by rw [eq]⟩,rfl⟩

theorem names_prefix (h : inspect i engine p b es = some r) :
    r.log.events = cut b es ∧ r.log.events <+: es ∧
    verify i engine p b r.log.events r = true := by
  obtain ⟨chk,word,t,run,rfl⟩ := observed.mp h
  have pref := initial b es
  refine ⟨rfl,pref,accepted.mpr ⟨chk,word,idempotent b es,?_⟩⟩
  by_cases short : b < price es
  · obtain ⟨more,eq⟩ := pref
    have hh : replay p (cut b es ++ more) = some t := by rw [eq];exact run
    obtain ⟨mid,ok,_⟩ := split_run hh
    exact ⟨mid,ok,by simp [finish,ledger,(cutoff b es).mpr short]⟩
  · simp only [finish,ledger,funded (Nat.le_of_not_gt short)]
    exact ⟨t,run,rfl⟩

theorem exact_receipt (ok : verify i engine p b es r = true) :
    r.log = ledger b es ∧ (r.result = .exhausted ↔ b < price es) ∧
      (∀ t, r.result = .normal t ↔ price es ≤ b ∧ replay p es = some t) := by
  obtain ⟨_,_,_,t,run,rfl⟩ := accepted.mp ok
  by_cases low : b < price es
  · simp [finish,ledger,shortage,low,Nat.not_le.mpr low]
  · simp [finish,ledger,shortage,low,Nat.le_of_not_gt low,run,eq_comm]

theorem terminal (ok : verify i engine p b es r = true) (low : r.result = .exhausted) :
    Exhausted b es ∧ r.log.left = 0 ∧
    ∀ a, a <+: es → a ≠ es → price a ≤ b := by
  obtain ⟨eq,iff,_⟩ := exact_receipt ok
  have bad := iff.mp low
  have hit := (accepted.mp ok).2.2.1 ▸ fails bad
  exact ⟨hit,by rw [eq];exact Nat.sub_eq_zero_of_le (Nat.le_of_lt bad),fun _ => proper hit⟩

theorem success_iff (h : inspect i engine p b es = some r) :
    r.result = .normal (.stop .ok) ↔ replay p es = some (.stop .ok) ∧ price es ≤ b := by
  obtain ⟨_,_,t,run,rfl⟩ := observed.mp h
  by_cases low : b < price es
  · simp [finish,ledger,(cutoff b es).mpr low,Nat.not_le.mpr low]
  · simp [finish,ledger,shortage,funded (Nat.le_of_not_gt low),low,Nat.le_of_not_gt low,run]

theorem success {ys}
    (h : verify i engine p b es r = true) (done : r.result = .normal (.stop .ok))
    (out : ys = (view r.log.events).written) :
    acceptsOutput i engine p es ys = true ∧
    ys = through (view es).received ∧ (10 ∉ ys → EndRead (view es)) ∧
    b = r.log.left + ys.length + Tight.overhead es := by
  have replayed := (((exact_receipt h).2.2 _).mp done).2
  have enough := (((exact_receipt h).2.2 _).mp done).1
  rw [(exact_receipt h).1] at out ⊢
  change ys = (view es).written at out
  have cost := (Tight.success_cost replayed).1
  have charged := Tight.no_cancel replayed
  subst ys
  have valid : execute i engine p es = some (.stop .ok) := checked_replay.mpr ⟨(accepted.mp h).1,replayed⟩
  refine ⟨decide_eq_true ⟨valid,rfl⟩,(StreamLine.success replayed).2.1,
    (StreamLine.success replayed).2.2,?_⟩
  simp only [ledger]
  omega

end StreamBudget
