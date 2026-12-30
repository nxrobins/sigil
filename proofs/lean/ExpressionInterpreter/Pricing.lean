import ExpressionInterpreter.Invalid
import ExpressionInterpreter.Finish

namespace ExpressionInterpreter
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase start assign finish Legal Protected Exit word base)
open ExpressionCompiler (region region_append region_preserve region_write extract live
  finishWord value lt ge plus previous less equal collect collected_literal fromRight
  shr BadHead classify broken step_drop next_token no_fault denied_heap replayHeap)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def price : Token → Nat
  | .lit _ => 10
  | .one _ => 19
  | .two _ => 28

def finalCost : List Word → Nat
  | [x] => 10 + count x.toInt.natAbs
  | _ => 1

def failureCost : Bytes → List Word → Nat
  | [],s => finalCost s
  | x::_,s => if x.toNat = 0 then 1 else popCost s + 1

-- Malformed tags still pay for the operands already read. The end
-- test charges one credit even when the final height is incorrect.
def bill : Nat → Bytes → List Word → Nat
  | 0,_,s => finalCost s
  | n+1,xs,s =>
    match head? xs with
    | none => failureCost xs s
    | some (t,tail) =>
      match evalOp s t with
      | none => popCost s + 1
      | some j => price t + bill n tail j

def fee (xs : Bytes) := bill xs.length xs []

theorem valid_bill (ts : List Token) {n s r} (space : ts.length ≤ n)
    (valid : ts.foldlM evalOp s = some r) :
    bill n (ts.flatMap Token.bytes) s = (ts.map price).sum + finalCost r := by
  induction ts generalizing n s with
  | nil =>
    have eq : s = r := Option.some.inj valid
    subst r;cases n <;> simp [bill,head?,failureCost]
  | cons t ts ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      rw [List.foldlM_cons] at valid
      rw [List.flatMap_cons,bill,head_ok]
      dsimp only
      cases h : evalOp s t with
      | none => simp [h] at valid
      | some j =>
        simp only [h,Option.bind_eq_bind,Option.bind_some] at valid
        have e := ih (Nat.le_of_succ_le_succ space) valid
        simp only [List.map_cons,List.sum_cons,Nat.add_assoc]
        exact congrArg (price t + ·) e

theorem price_tree (t : Term) :
    (t.tokens.map price).sum = 10 * leaves t + 19 * single t + 28 * (leaves t-1) := by
  induction t with
  | const => rfl
  | unary o t h =>
    simp only [Term.tokens,List.map_append,List.sum_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,price,leaves,single]
    omega
  | binary o a b h₁ h₂ =>
    have x := (shape a).1
    have y := (shape b).1
    simp only [Term.tokens,List.map_append,List.sum_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,price,leaves,single]
    omega

theorem valid_fee (t : Term) : fee (source t) = readerFee t := by
  have valid := calc_stack [] t.tokens
  rw [tree] at valid
  change t.tokens.foldlM evalOp [] = some [t.value] at valid
  unfold fee source
  rw [valid_bill _ (source_length t.tokens) valid,price_tree,finalCost,readerFee,count]
  omega

end ExpressionInterpreter
