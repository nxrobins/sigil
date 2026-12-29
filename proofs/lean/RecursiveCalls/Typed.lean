import RecursiveCalls.Parity

namespace RecursiveCalls
open Codec.Air
open DirectCalls

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

-- T and D have a common grammar here. The two arms return an
-- expression, with one optional immutable binding to an input byte.
inductive Expr where
  | lit (n : Nat)
  | localVar (id : Nat) (nonzero : Bool := false)
  | bin (op : Binary) (left right : Expr)
  | call (id : Nat) (arg : Expr)

def Expr.words : Expr → List Nat
  | .lit n => [0,n]
  | .localVar i nz => [1,i,nz.toNat]
  | .bin op l r => op.tag :: (l.words ++ r.words)
  | .call i x => 19 :: i :: x.words

def Expr.eval (r : Regs) : Expr → (Nat → Plan) → Plan
  | .lit n,k => if n < 2^63 then k n else .bad
  | .localVar i nz,k =>
    match r i with
    | none => .bad
    | some n => if nz && n == 0 then .bad else k n
  | .bin op l b,k => l.eval r fun a => b.eval r fun v =>
      match compute op a v with
      | some n => k n
      | none => .bad
  | .call i x,k => x.eval r fun n => .ask i n k

structure Branch where
  test : Expr
  yes : Expr
  binding : Option (Nat × Nat)
  no : Expr

def Branch.words (b : Branch) : List Nat :=
  [1,26] ++ b.test.words ++ [1,28] ++ b.yes.words ++
    (match b.binding with
      | none => [1,28]
      | some (id,p) => [2,20,id,6,1,p,0,28]) ++ b.no.words

-- The restricted test has to be pure and terminate before either arm.
inductive Request where
  | finish (rest : Plan)
  | read (ptr : Nat) (resume : Nat → Plan)

def Branch.run (b : Branch) (r : Regs) : Request :=
  match b.test.eval r Plan.ret with
  | .ret 0 =>
    match b.binding with
    | none => .finish (b.no.eval r Plan.ret)
    | some (id,p) =>
      match r p with
      | none => .finish .bad
      | some ptr => .read ptr fun v => b.no.eval (put r id v) Plan.ret
  | .ret _ => .finish (b.yes.eval r Plan.ret)
  | _ => .finish .bad

def typedHelper (i : Nat) : Branch :=
  ⟨.bin .eq (.localVar 0) (.lit 0),.lit (1-i),none,
    .call (1-i) (.bin .sub (.localVar 0 true) (.lit 1))⟩

def packed : Expr := .bin .mul (.localVar 1) (.lit 4294967296)

def typedMain : Branch :=
  ⟨.bin .eq (.localVar 2) (.lit 0),packed,some (3,1),
    .bin .add packed (.call 0 (.localVar 3))⟩

def syntaxWords := [0x52544301,0,0] ++ (typedHelper 0).words ++
    [1,0] ++ (typedHelper 1).words ++ [2,1,2] ++ typedMain.words

def typedBody (i x : Nat) :=
  (typedHelper i).run (put (fun _ => none) 0 x)

theorem lowering {i x} (hi : i < 2) (hx : x < 256) :
    typedBody i x = .finish (body (code i) x) := by
  cases x with
  | zero =>
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl|rfl <;> rfl
  | succ x =>
    rw [parity_step i x hx]
    have lt : x+1 < 2^63 := by omega
    simp [typedBody,typedHelper,Branch.run,Expr.eval,compute,guard,put,lt]

def typedRun : Nat → Runner
  | 0 => fun _ _ _ => .fault
  | n+1 => fun i x s =>
    if i < 2 ∧ x < 256 then
      match typedBody i x with
      | .finish p => performPlan (typedRun n) p s
      | .read .. => .fault
    else .fault

theorem typed_simulates (n) : typedRun n = executeGroup parity n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i x s
    simp only [typedRun,ih]
    split
    · rename_i valid
      simp only [lowering valid.1 valid.2,executeGroup,(parity_id valid.1).1]
      rw [activate,if_pos (by simpa [helperDef] using valid.2)]
      rfl
    rename_i invalidCall
    have none : lookup parity i x = none := by
      by_cases hi : i < 2
      · simp [lookup,(parity_id hi).1,Contract.lookup,helperDef,show ¬x < 256 by omega]
      simp [lookup,List.getElem?_eq_none (show parity.length ≤ i by change 2 ≤ i; omega)]
    exact (invalid none _ _).symm
end RecursiveCalls
