import ReadHelpers.Loop
import ReadHelpers.Limits

namespace ReadHelpers
open CsvRead ReadRuntime

structure Subject where
  reader : Artifact
  input : Program Input.Op
  output : Program Output.Op

def canonical : Subject := ⟨reference,Input.graph,Output.graph⟩

def accepts (s : Subject) :=
  ReadRuntime.check s.reader && decide (s.input = Input.graph) && decide (s.output = Output.graph)

theorem exact_subject {s} : accepts s = true ↔ s = canonical := by
  cases s
  simp [accepts,canonical,ReadRuntime.exact,and_assoc]

/-- Fixed programs are executed only after exact comparison. Category
    mismatch is an explicit refusal. Invalid model inputs return none. -/
def assess (s : Subject) (r : Request) (h : Host) (m : Memory) (b : Nat) :
    Option Report := do
  guard (accepts s)
  if !r.category then return .refused
  guard (h.arena.pages ≤ 256 ∧ r.bump ≤ h.arena.size ∧ b < 18446744073709551616)
  let some arg := copyOut m 1024 r.input.length | none
  guard (arg = r.input)
  let x ← runHost h r m
  resumeGuest r h m b x

variable {s : Subject} {r : Request} {h : Host} {m : Memory} {b : Nat}

theorem mismatch (diff : s ≠ canonical) (r h m b) : assess s r h m b = none := by
  have no := Bool.eq_false_iff.mpr (mt exact_subject.mp diff)
  simp [assess,no,guard]

theorem same (ok : accepts s = true) (r h m b) :
    assess s r h m b = verify s.reader r h m b := by
  have pass : ReadRuntime.check s.reader = true :=
    (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp ok).1).1
  cases cat : r.category
  · simp [assess,verify,ok,pass,cat,guard]
  by_cases limits : h.arena.pages ≤ 256 ∧ r.bump ≤ h.arena.size ∧ b < 18446744073709551616
  · cases read : copyOut m 1024 r.input.length with
    | none => simp [assess,verify,ok,pass,cat,guard,limits,read]
    | some xs =>
      by_cases eq : xs = r.input
      · subst xs
        have pos : Placed h.arena r m := ⟨limits.1,limits.2.1,loaded read⟩
        simp [assess,verify,ok,pass,cat,guard,limits,read,run,same_host pos]
      · simp [assess,verify,ok,pass,cat,guard,limits,read,eq]
        rfl
  · simp [assess,verify,ok,pass,cat,guard,limits]
    rfl

theorem refused : assess s r h m b = some .refused ↔ s = canonical ∧ r.category = false := by
  by_cases diff : s = canonical
  · rw [same (exact_subject.mpr diff),refusal,diff]
    simp [canonical]
  · rw [mismatch diff]
    simp [diff]

theorem result (stable : Stable (h.world r) r) (ys) :
    (∃ hist obs, assess s r h m b = some (.ran hist obs (.ok ys))) ↔
      s = canonical ∧ Placed h.arena r m ∧ b < 18446744073709551616 ∧
        ∃ xs, Delivered r (h.world r) xs ∧ xs.length < b ∧ ys = header xs := by
  by_cases diff : s = canonical
  · rw [same (exact_subject.mpr diff),answer_iff stable,diff]
    simp [canonical]
  · rw [mismatch diff]
    simp [diff]

end ReadHelpers
