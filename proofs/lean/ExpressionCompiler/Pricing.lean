import ExpressionCompiler.Tokens

namespace ExpressionCompiler
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase start assign finish Legal Protected Exit word base)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def price : Token → Nat
  | .lit _ => 20
  | _ => 1

-- The final test or first failing token always costs one credit.
-- A truncated literal never starts either of the inner loops.
def bill : Nat → Bytes → Nat → Nat
  | 0,_,_ => 1
  | n+1,xs,d =>
    match head? xs with
    | none => 1
    | some (t,tail) =>
      match advance d t with
      | none => 1
      | some d' => price t + bill n tail d'

def fee (xs : Bytes) := bill xs.length xs 0

theorem bounded_bill (n : Nat) (xs : Bytes) (d : Nat) :
    1 ≤ bill n xs d ∧ bill n xs d ≤ xs.length + 1 + 11*(xs.length/9) := by
  induction n generalizing d xs with
  | zero => rw [bill];omega
  | succ n ih =>
    match xs with
    | [] => simp [bill,head?]
    | x::xs =>
      rcases classify x xs with bad|⟨t,tail,h⟩
      · rw [bill,broken bad];dsimp;omega
      rw [h,bill,head_ok,List.length_append]
      dsimp only
      cases e : advance d t with
      | none => dsimp;omega
      | some j =>
        dsimp only
        have u := ih tail j
        cases t with
        | lit v => change 1 ≤ 20 + _ ∧ 20 + bill n tail j ≤ 9+tail.length+1+11*((9+tail.length)/9)
                   omega
        | one op => cases op <;> simp only [price,Token.bytes,List.length_cons,List.length_nil] <;> omega
        | two op => cases op <;> simp only [price,Token.bytes,List.length_cons,List.length_nil] <;> omega

theorem limit {xs : Bytes} (small : xs.length ≤ bound) :
    1 ≤ fee xs ∧ fee xs ≤ 9102 := by
  unfold bound at small
  unfold fee
  have h := bounded_bill xs.length xs 0
  omega

theorem valid_bill (ts : List Token) {n c r} (space : ts.length ≤ n)
    (valid : ts.foldlM put c = some r) :
    bill n (ts.flatMap Token.bytes) c.height = (ts.map price).sum + 1 := by
  induction ts generalizing n c with
  | nil => cases n <;> rfl
  | cons t ts ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      rw [List.foldlM_cons,put] at valid
      rw [List.flatMap_cons,bill,head_ok]
      dsimp only
      cases h : advance c.height t with
      | none => simp [h] at valid
      | some d =>
        simp only [h,Option.map_some,Option.bind_eq_bind,Option.bind_some] at valid
        have e := ih (Nat.le_of_succ_le_succ space) valid
        simp only [List.map_cons,List.sum_cons,Nat.add_assoc]
        exact congrArg (price t + ·) e

theorem price_tree (t : Term) : (t.tokens.map price).sum + 1 = writerFee t := by
  induction t with
  | const => rfl
  | unary o t h =>
    unfold writerFee at *
    simp only [Term.tokens,List.map_append,List.sum_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,price,leaves,single]
    omega
  | binary o a b h₁ h₂ =>
    have x := (shape a).1
    have y := (shape b).1
    unfold writerFee at *
    simp only [Term.tokens,List.map_append,List.sum_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,price,leaves,single]
    omega

theorem valid_fee (t : Term) : fee (source t) = writerFee t := by
  have valid := generates t.tokens [] []
  rw [tree] at valid
  exact (valid_bill _ (source_length t.tokens) valid).trans (price_tree t)

end ExpressionCompiler
