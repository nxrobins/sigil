import Functional.Wasm.Binary

namespace Functional.Wasm.Spec.Equation

/- Closed expression language for the integer clauses used by the pilot.
   No external code, tactics or names are interpreted. The three parameters
   are the bit width, first operand (or byte) and second operand (or tail).
   Only the signed comparison uses a call to the signed interpretation. -/
inductive Expr where
  | width | left | right
  | lit (n : Nat)
  | add (x y : Expr)
  | sub (x y : Expr)
  | mul (x y : Expr)
  | mod (x y : Expr)
  | pow (x y : Expr)
  | signed (n x : Expr)

inductive Test where
  | lt (x y : Expr)
  | le (x y : Expr)
  | eq (x y : Expr)
  | both (p q : Test)

abbrev Signed := Nat → Nat → Int

def Expr.run (w a b : Nat) (sign : Signed) : Expr → Int
  | .width => w
  | .left => a
  | .right => b
  | .lit n => n
  | .add x y => run w a b sign x + run w a b sign y
  | .sub x y => run w a b sign x - run w a b sign y
  | .mul x y => run w a b sign x * run w a b sign y
  | .mod x y => run w a b sign x % run w a b sign y
  | .pow x y => run w a b sign x ^ (run w a b sign y).toNat
  | .signed n x => sign (run w a b sign n).toNat (run w a b sign x).toNat

def Test.run (w a b : Nat) (sign : Signed) : Test → Bool
  | .lt x y => decide (x.run w a b sign < y.run w a b sign)
  | .le x y => decide (x.run w a b sign ≤ y.run w a b sign)
  | .eq x y => decide (x.run w a b sign = y.run w a b sign)
  | .both p q => run w a b sign p && run w a b sign q

/-- Used for the clauses with no function calls, including the body of
    signed itself. The extractor rejects a nested call in those clauses. -/
def inert : Signed := fun _ _ => 0

structure Clause where
  result : Expr
  guard : Test

def Clause.apply (c : Clause) (w a b : Nat) : Option Int :=
  if c.guard.run w a b inert then some (c.result.run w a b inert) else none

end Functional.Wasm.Spec.Equation
