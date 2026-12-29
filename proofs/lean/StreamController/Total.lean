import StreamController.Prefix
import StreamController.WaitBound
import StreamController.Binding

namespace StreamController
open StreamLine StreamBudget

/-- The service credits are an upper bound. Only requests that the
    controller actually issued consume a turn. Unused future choices in
    a schedule are inert. Explicit transcripts must still pass certify. -/
def service (i : Image) (e : Engine) (p : Policy) (b : Nat) (source : Bytes)
    (q : Schedule) (credit : Nat) : Option Bytes := do
  let reserve := script q credit 0
  let o ← drive i e p b source reserve
  let used := reserve.take o.record.report.log.events.length
  answer i e p b source used {o with unused:=[]}

variable {i : Image} {e : Engine} {p : Policy} {b credit : Nat} {source : Bytes}
  {q : Schedule} {o : Observation} {ys : Bytes}

theorem serves (run : drive i e p b source (script q credit 0) = some o) :
    service i e p b source q credit = some ys ↔
      o.record.report.result = .normal (.stop .ok) ∧ ys = through source := by
  have cert := (consumed run).2
  by_cases done : o.record.report.result = .normal (.stop .ok)
  · have y := (exactly run done).2.1
    simp [service,run,answer,cert,done,y]
    exact eq_comm
  · simp [service,run,answer,cert,done]

theorem predicted (valid : checked i = true) (word : b < 2^64) (a : Granted p)
    (e source q credit ys) :
    service i e p b source q credit = some ys ↔
      ys = through source ∧ ∃ r,
        inspect i e p b (session p q credit source) = some r ∧
        r.result = .normal (.stop .ok) := by
  obtain ⟨r,h,_⟩ := StreamBudget.legal valid word a e credit q source
  have existsRun : ∃ o, drive i e p b source (script q credit 0) = some o := by
    simp [drive,valid,word]
  obtain ⟨o,out⟩ := existsRun
  rw [serves out,equivalent a h out,h]
  simp [and_comm]

theorem threshold (valid : checked i = true) (word : b < 2^64) (a : Granted p)
    (slots : 2 * source.length + 4 ≤ credit) (e q ys) :
    service i e p b source q credit = some ys ↔
      ys = through source ∧ debits (session p q credit source) ≤ b := by
  rw [predicted valid word a]
  obtain ⟨r,h,_⟩ := StreamBudget.legal valid word a e credit q source
  rw [h]
  simp only [Option.some.injEq,exists_eq_left']
  rw [(complete_iff a slots h).1]

theorem required (valid : checked i = true) (word : b < 2^64) (a : Granted p)
    (slots : 2 * source.length + 4 ≤ credit) (enough : 2 * source.length + 1 ≤ b)
    (e q) :
    service i e p b source q credit = some (through source) := by
  obtain ⟨r,h,done,_⟩ := StreamBudget.required valid a word slots enough e q
  exact (predicted valid word a ..).mpr ⟨rfl,r,h,done⟩

theorem joint (valid : checked i = true) (word : b < 2^64) (e : Engine) (n credit : Nat) :
    (∀ p q source, Granted p → source.length = n →
      service i e p b source q credit = some (through source))
      ↔ 2*n+4 ≤ credit ∧ 2*n+1 ≤ b := by
  constructor
  · intro all
    apply (Simultaneous.joint valid word e n credit).mp
    intro p q source grant length
    exact ((predicted valid word grant ..).mp (all p q source grant length)).2
  · rintro ⟨slots,fee⟩ p q source grant len
    subst n
    exact required valid word grant slots fee e q

theorem denied_service (valid : checked i = true) (word : b < 2^64) (no : ¬ Granted p)
    (e source q credit) : service i e p b source q credit = none := by
  simp [service,denied valid word no,answer]

end StreamController
