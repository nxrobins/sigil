import CodecTyped.Programs

namespace Codec.Typed
open Air

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def satisfies (v : Nat) (c : Nat × Nat) : Bool :=
  match c.1 with
  | 4 => decide (v < c.2)
  | 13 => v == c.2
  | 16 => decide (v ≥ c.2)
  | 17 => decide (v ≤ c.2)
  | 18 => decide (v > c.2)
  | 20 => v != c.2
  | _ => false

-- This fragment has one public parameter, no heap, calls, writes or
-- loops. There is no fallback for an unrecognized expression or statement.
def pureExpr (param : Key) (v : Nat) : Expr → Option Nat
  | .num n => if n < 2^63 then some n else none
  | .get k cs => if k == param && cs.all (satisfies v) then some v else none
  | .bin op l r => do
    let a ← pureExpr param v l
    let b ← pureExpr param v r
    compute op a b
  | _ => none

-- Outer none means failure, inner none means normal fallthrough.
def pureBody (param : Key) (v : Nat) : Body → Option (Option Nat)
  | .stop [] => some none
  | .ret [] e => (pureExpr param v e).map some
  | .branch [] e y n k => do
    let a ← pureExpr param v e
    let r ← if a = 0 then pureBody param v n else pureBody param v y
    match r with
    | some _ => some r
    | none => pureBody param v k
  | _ => none

def helperEval (p : Program) (x : Nat) :=
  (pureBody p.param x p.helper).join

def target (t : Tool) : Target := checkedCall t (helperEval (program t))

def table (t : Tool) :=
  (List.range (domain t)).all fun x =>
    helperEval (program t) x == some (summary t x)

set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

theorem tables (t : Tool) : table t = true := by
  cases t <;> decide +kernel

theorem helper_result (t : Tool) (x : Nat) (hx : x < domain t) :
    helperEval (program t) x = some (summary t x) :=
  eq_of_beq (List.all_eq_true.mp (tables t) _ (List.mem_range.mpr hx))

theorem same_helper (t : Tool) : target t = real t := by
  funext x
  unfold target real checkedCall
  split
  · rename_i h
    rw [helper_result _ _ h,summary_ok _ _ h]
  rfl

end Codec.Typed
