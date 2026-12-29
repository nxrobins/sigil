import Expressions.Compile
import Expressions.Interpret

namespace Expressions

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

-- All stack elements in this fragment have type i64. Reject underflow
-- and require exactly one result at the implicit function boundary.
def stackStep : Nat → Ins → Option Nat
  | n,.imm _ | n,.minus => some (n+1)
  | n+2,_ => some (n+1)
  | _,_ => none

def checked (is : Code) : Bool := is.foldlM stackStep 0 == some 1

theorem stack_step (s : List Word) (i : Ins) :
    stackStep s.length i = (step s i).map List.length := by
  match s with
  | [] | [_] | _::_::_ => cases i <;> rfl

theorem stack_check (is : Code) (s : List Word) :
    is.foldlM stackStep s.length = (run is s).map List.length := by
  unfold run
  induction is generalizing s with
  | nil => rfl
  | cons i is ih =>
    rw [List.foldlM_cons,List.foldlM_cons,stack_step]
    cases step s i with
    | none => rfl
    | some s' => exact ih s'

theorem validates (t : Term) : checked (code t) = true := by
  have h := stack_check (code t) []
  rw [execute] at h
  exact beq_iff_eq.mpr h

def load (raw : Bytes) : Option Code := do
  let is ← decode raw
  guard (checked is)
  return is

def invoke (raw : Bytes) : Option Word := do
  let is ← load raw
  let [w] ← run is [] | none
  return w

theorem cost_byte (x : Token) :
    (body (emit x)).length ≤ 3*x.bytes.length ∧
      (emit x).length ≤ 2*x.bytes.length := by
  cases x with
  | lit w => exact (show 11 ≤ 3*9 ∧ 1 ≤ 2*9 by decide)
  | one o => cases o <;> decide
  | two o => cases o <;> decide

theorem cost (ts : List Token) :
    (body (ts.flatMap emit)).length ≤ 3*(ts.flatMap Token.bytes).length ∧
    (ts.flatMap emit).length ≤ 2*(ts.flatMap Token.bytes).length := by
  induction ts with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons x xs ih =>
    have h := cost_byte x
    unfold body at *
    simp only [List.flatMap_cons,List.flatMap_append,List.length_append]
    omega

theorem size (t : Term) :
    (image (code t)).length ≤ 3*(source t).length + 37 ∧
    (code t).length ≤ 2*(source t).length :=
  ⟨by rw [image,framed_length];exact Nat.add_le_add_right (cost t.tokens).1 _, (cost t.tokens).2⟩

theorem loaded {t} (h : (source t).length ≤ bound) :
    load (image (code t)) = some (code t) := by
  have k : (body (code t)).length ≤ 3*(source t).length := (cost t.tokens).1
  have fit : (body (code t)).length + 5 < 16384 := by unfold bound at h; omega
  simp [load,module_bytes _ fit,validates,guard]

theorem returns {t} (h : (source t).length ≤ bound) :
    invoke (image (code t)) = some t.value := by
  rw [invoke,loaded h]
  simp [execute]

theorem no_module : invoke bad = none := by decide +kernel

theorem agrees {xs : Bytes} (h : xs.length ≤ bound) :
    invoke (compile xs) = evaluate xs := by
  rw [compile,compilation,evaluates]
  cases eq : parse xs with
  | none => exact no_module
  | some t =>
    rw [←(parse_iff ..).mp eq] at h
    exact returns h

theorem output {xs : Bytes} (h : xs.length ≤ bound) :
    ((invoke (compile xs)).map line).getD bad = interpret xs := by
  rw [agrees h]; rfl

end Expressions
