import ExpressionInterpreter.Residual

namespace ExpressionInterpreter
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase start assign finish Legal Protected Exit word base)
open ExpressionCompiler (region region_append region_preserve region_write extract live
  finishWord value lt ge plus previous less equal collect collected_literal fromRight
  shr BadHead classify broken step_drop next_token no_fault denied_heap replayHeap)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem bad_head {xs r w i s bs} (a : Ready xs i s r w) (h : BadHead bs)
    (suffix : (bytes xs).drop i = bs) (len : i+bs.length = xs.size)
    (pay : w.fuel = failureCost bs s) : Returns (live 1 r w) bad := by
  cases h with
  | short tail lt => exact truncated a suffix len lt pay
  | unknown x tail gt =>
    rw [failureCost,if_neg (by omega)] at pay
    simp only [List.length_cons] at len
    exact unknown a suffix gt (by omega) pay

theorem underflow {xs r w i s tail t} (a : Ready xs i s r w)
    (suffix : (bytes xs).drop i = Token.bytes t ++ tail)
    (hi : i+t.bytes.length ≤ xs.size) (no : evalOp s t = none)
    (pay : w.fuel = popCost s + 1) : Returns (live 1 r w) bad := by
  cases t with
  | lit => contradiction
  | one op =>
    have eq : (Token.one op).bytes = [unary op] := by cases op <;> rfl
    rw [eq,List.singleton_append] at suffix
    cases s with
    | nil => exact missing a suffix (by cases op <;> decide) pay
    | cons => cases op <;> contradiction
  | two op =>
    have eq : (Token.two op).bytes = [binary op] := by cases op <;> rfl
    rw [eq,List.singleton_append] at suffix
    rw [eq] at hi
    cases s with
    | nil => exact missing a suffix (by cases op <;> decide) pay
    | cons y s =>
      cases s with
      | nil => exact insufficient a suffix (by cases op <;> decide) hi pay
      | cons => cases op <;> contradiction

theorem consume {xs r w i s tail t j} (a : Ready xs i s r w)
    (suffix : (bytes xs).drop i = Token.bytes t ++ tail)
    (hi : i+t.bytes.length ≤ xs.size) (pay : price t ≤ w.fuel)
    (ok : evalOp s t = some j) : Next (live 1 r w) xs (i+t.bytes.length) j (price t) := by
  cases t with
  | lit x =>
    cases ok
    exact literal (x := x) (tail := tail) a suffix hi pay
  | one op =>
    have eq : (Token.one op).bytes = [unary op] := by cases op <;> rfl
    rw [eq,List.singleton_append] at suffix
    rw [eq] at hi ⊢
    cases s with
    | nil => cases op <;> contradiction
    | cons x s =>
      have out := take_one op a suffix hi pay
      cases op <;> cases ok <;> exact out
  | two op =>
    have eq : (Token.two op).bytes = [binary op] := by cases op <;> rfl
    rw [eq,List.singleton_append] at suffix
    rw [eq] at hi ⊢
    cases s with
    | nil => cases op <;> contradiction
    | cons y s =>
      cases s with
      | nil => cases op <;> contradiction
      | cons x s =>
        have out := take_two op a suffix hi pay
        cases op <;> cases ok <;> exact out

end ExpressionInterpreter
