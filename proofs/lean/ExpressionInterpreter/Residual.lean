import ExpressionInterpreter.Pricing

namespace ExpressionInterpreter
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase start assign finish Legal Protected Exit word base)
open ExpressionCompiler (region region_append region_preserve region_write extract live
  finishWord value lt ge plus previous less equal collect collected_literal fromRight
  shr BadHead classify broken step_drop next_token no_fault denied_heap replayHeap)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def answer : List Word → Bytes
  | [x] => line x
  | _ => bad

def resume (xs : Bytes) (s : List Word) :=
  ((tokenize xs).bind fun ts => (ts.foldlM evalOp s).map answer).getD bad

theorem original (xs : Bytes) : resume xs [] = interpret xs := by
  unfold interpret evaluate resume
  cases tokenize xs with
  | none => rfl
  | some ts =>
    simp only [Option.bind_eq_bind,Option.bind_some]
    cases ts.foldlM evalOp [] with
    | none => rfl
    | some s => match s with | [] | [_] | _::_::_ => rfl

theorem last (s : List Word) : resume [] s = answer s := rfl

theorem refusal {xs} (h : BadHead xs) (s : List Word) :
    resume xs s = bad := by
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

theorem reject_arity {t s} (no : evalOp s t = none) (tail) :
    resume (t.bytes ++ tail) s = bad := by
  rw [resume,next_token]
  cases tokenize tail with
  | none => rfl
  | some ts => simp [List.foldlM_cons,no]

theorem resume_more {t s j} (ok : evalOp s t = some j) (tail) :
    resume (t.bytes ++ tail) s = resume tail j := by
  rw [resume,next_token,resume]
  cases tokenize tail with
  | none => rfl
  | some ts => simp [List.foldlM_cons,ok]

theorem depth {t s j} (ok : evalOp s t = some j) :
    (imageOf j).length ≤ (imageOf s).length + t.bytes.length ∧
    price t + 10*j.length ≤ 19*t.bytes.length + 10*s.length ∧ 1 ≤ j.length := by
  rw [footprint,footprint]
  cases t with
  | lit x =>
    change some (x::s) = some j at ok
    cases ok
    change 8*(s.length+1) ≤ 8*s.length + 9 ∧
      10 + 10*(s.length+1) ≤ 19*9 + 10*s.length ∧ 1 ≤ s.length+1
    omega
  | one op =>
    cases s with
    | nil => cases op <;> contradiction
    | cons x s =>
      cases op <;> cases ok <;> simp only [price,Token.bytes,List.length_cons,List.length_nil] <;> omega
  | two op =>
    cases s with
    | nil => cases op <;> contradiction
    | cons y s =>
      cases s with
      | nil => cases op <;> contradiction
      | cons x s =>
        cases op <;> cases ok <;> simp only [price,Token.bytes,List.length_cons,List.length_nil] <;> omega

end ExpressionInterpreter
