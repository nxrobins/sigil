import ExpressionCompiler.Pricing

namespace ExpressionCompiler
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase start assign finish Legal Protected Exit word base)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

-- Residual specification with an arbitrary validated prefix.
def finishCursor (c : Cursor) : Option Bytes := do
  guard (c.height = 1)
  return frame c.written.reverse

def resume (xs : Bytes) (d : Nat) (ys : Bytes) :=
  ((tokenize xs).bind fun ts => (ts.foldlM put ⟨d,ys.reverse⟩).bind finishCursor).getD bad

theorem original (xs : Bytes) : resume xs 0 [] = compile xs := rfl

theorem last (d : Nat) (ys : Bytes) :
    resume [] d ys = if d = 1 then frame ys else bad := by
  rw [resume,(tokenized [] []).mpr rfl]
  by_cases h : d = 1 <;> simp [finishCursor,guard,h,failure]

theorem refusal {xs} (h : BadHead xs) (d : Nat) (ys : Bytes) :
    resume xs d ys = bad := by
  have none : tokenize xs = none := by
    cases k : tokenize xs with
    | none => rfl
    | some ts =>
      have eq := (tokenized xs ts).mp k
      subst xs
      cases ts with
      | nil => cases h
      | cons t ts =>
        have z := broken h
        rw [List.flatMap_cons,head_ok] at z
        contradiction
  rw [resume,none]
  rfl

theorem next_token (t : Token) (tail : Bytes) :
    tokenize (t.bytes ++ tail) = (tokenize tail).map (t :: ·) := by
  cases e : tokenize tail with
  | some ts =>
    exact (tokenized _ _).mpr (by rw [List.flatMap_cons,(tokenized _ _).mp e])
  | none =>
    cases h : tokenize (t.bytes ++ tail) with
    | none => rfl
    | some ts =>
      have eq := (tokenized _ _).mp h
      have k := head_ok t tail
      rw [←eq] at k
      cases ts with
      | nil => contradiction
      | cons x xs =>
        rw [List.flatMap_cons,head_ok] at k
        have rest := congrArg Prod.snd (Option.some.inj k)
        have u := (tokenized tail xs).mpr rest
        rw [e] at u
        contradiction

theorem reject_arity {t d} (no : advance d t = none) (tail ys) :
    resume (t.bytes ++ tail) d ys = bad := by
  rw [resume,next_token]
  cases tokenize tail with
  | none => rfl
  | some ts => simp [List.foldlM_cons,put,no]

theorem resume_more {t d j} (ok : advance d t = some j) (tail ys) :
    resume (t.bytes ++ tail) d ys = resume tail j (ys ++ chunk t) := by
  rw [resume,next_token,resume]
  cases tokenize tail with
  | none => rfl
  | some ts => simp [List.foldlM_cons,put,ok]

theorem widths (t : Token) : (chunk t).length ≤ 3*t.bytes.length ∧ 1 ≤ price t := by
  cases t with
  | lit => exact ⟨show 11 ≤ 3*9 by decide,show 1 ≤ 20 by decide⟩
  | one op => cases op <;> decide
  | two op => cases op <;> decide

theorem depth_le {d t j} (ok : advance d t = some j) : j ≤ d+1 := by
  match d,t with
  | _,.lit _ | _+1,.one _ | _+2,.two _ | 0,.one _ | 0,.two _ | 1,.two _ =>
    simp only [advance,Option.some.injEq,reduceCtorEq] at ok <;> omega

end ExpressionCompiler
