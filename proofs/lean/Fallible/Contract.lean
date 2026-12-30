import Fallible.Generic
import Fallible.Storage

namespace Fallible

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

abbrev Byte := Fin 256
abbrev Input := List Byte

-- The mathematical contract describes a two-place decimal, ignoring the
-- suffix. "Absent" and malformed digits both return a successful empty slice.
def decimal (x : Nat) := 48 ≤ x ∧ x ≤ 57
instance (x : Nat) : Decidable (decimal x) := inferInstanceAs (Decidable (48 ≤ x ∧ x ≤ 57))

def requested : Input → List Nat
  | a::b::_ => if decimal a.val ∧ decimal b.val then
      [(a.val - 48) * 10 + (b.val - 48)] else []
  | _ => []

def errorCode (x : Nat) := if x < 48 then 1 else 2

inductive Route where
  | short
  | first (err : Nat)
  | second (hi err : Nat)
  | both (hi lo : Nat)
  deriving DecidableEq, Repr

def classify : Input → Route
  | a::b::_ => if decimal a.val then
      if decimal b.val then .both (a.val - 48) (b.val - 48)
      else .second (a.val - 48) (errorCode b.val)
    else .first (errorCode a.val)
  | _ => .short

def Route.payload : Route → Nat
  | .short => 0
  | .first e | .second _ e => e
  | .both a b => a * 10 + b

def Route.valid : Route → Bool
  | .both .. => true
  | _ => false

def Route.credits : Route → Nat
  | .short => 0
  | .first _ => 3
  | .second .. => 5
  | .both .. => 7

def Route.storage : Route → Nat
  | .short => 0
  | .first _ => 12
  | .second .. => 24
  | .both .. => 36

-- Each call's record is retained in the same fresh arena. Err returns an
-- existing pointer, so it adds neither a fourth record nor a second fee.
def Route.reference : Route → Option Nat
  | .short => none
  | .first _ => some 0
  | .second .. => some 12
  | .both .. => some 24

theorem answer (xs) : requested xs =
    if (classify xs).valid then [(classify xs).payload] else [] := by
  match xs with
  | [] | [_] => rfl
  | a::b::_ =>
    by_cases x : decimal a.val <;> by_cases y : decimal b.val <;>
      simp [requested,classify,x,y,Route.valid,Route.payload]

theorem small (xs) : (classify xs).payload < 100 := by
  match xs with
  | [] | [_] => decide +revert
  | a::b::_ =>
    simp only [classify, decimal, errorCode]
    (repeat' split) <;> simp only [Route.payload] <;> omega

theorem exact_reference (xs p) (h : (classify xs).reference = some p) :
    p + 12 = (classify xs).storage := by
  cases hx : classify xs <;> simp [hx,Route.reference,Route.storage] at h ⊢ <;> omega

structure Plan where
  trace : Trace
  output : List Nat
  deriving DecidableEq, Repr

-- Offset and length are exposed separately from the contents. Empty
-- success points to the original input. A nonempty slice is always fresh.
def scaled (x y : Nat) := if y = 4294967296 then x <<< 32 else x*y

theorem scaled_exact (x y : Nat) : scaled x y = x * y := by
  unfold scaled
  split
  · rename_i h
    subst y
    exact Nat.shiftLeft_eq x 32
  rfl

def packed (xs : Input) (p : Plan) : Nat :=
  if p.output.isEmpty then scaled 1024 4294967296
  else scaled (1024 + xs.length + (size p.trace - 1)) 4294967296 + 1

def visible (p : Plan) (b m : Nat) : Option (List Nat) :=
  if (settle b m p.trace).pending = none then some p.output else none

theorem visibility (p b m) : visible p b m =
    if fuel p.trace ≤ b ∧ size p.trace ≤ m then some p.output else none := by
  simp [visible,completed,Fits]

end Fallible
