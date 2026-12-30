import Codec.Profile

namespace Codec.Air

inductive Binary where
  | add | mul | lt | div | sub | eq | ge | le | gt
deriving DecidableEq, Repr

def Binary.tag : Binary → Nat
  | .add => 2 | .mul => 3 | .lt => 4 | .div => 5 | .sub => 12 | .eq => 13
  | .ge => 16 | .le => 17 | .gt => 18

inductive Op where
  | lit (x n : Nat) | copy (x y : Nat)
  | bin (o : Binary) (x y z : Nat)
  | load (x y : Nat) | alloc (x y : Nat) | store (x y : Nat)
  | call (dst fn arg : Nat) | pay
deriving DecidableEq, Repr

inductive Exit where
  | ret (x : Nat)
  | jump (n : Nat)
  | loop (x y z : Nat)
  | branch (x y z merge : Nat)
deriving DecidableEq, Repr

structure Block where
  ops : List Op
  exit : Exit
deriving DecidableEq, Repr

structure Fn where
  slots : List Nat
  blocks : List Block
deriving DecidableEq, Repr

def Op.words : Op → List Nat
  | .lit x n => [0,x,n,0,0]
  | .copy x y => [1,x,y,0,0]
  | .bin o x y z => [o.tag,x,y,z,0]
  | .load x y => [6,x,y,0,0]
  | .pay => [11,1,0,0,0]
  | .alloc x y => [14,x,y,0,0]
  | .store x y => [15,x,y,0,0]
  | .call x f y => [19,x,f,y,0]

def Exit.words : Exit → List Nat
  | .ret x => [7,x,0,0,0]
  | .jump n => [8,n,0,0,0]
  | .loop x y z => [9,x,y,z,0]
  | .branch x y z m => [10,x,y,z,m]

def Block.words (b : Block) :=
  (b.ops.length+1) :: (b.ops.flatMap Op.words ++ b.exit.words)

def Fn.words (f : Fn) (arity : Nat) :=
  [0x43444101,arity,f.slots.length] ++ f.slots ++ [f.blocks.length] ++ f.blocks.flatMap Block.words

def Binary.type : Binary → Nat
  | .add | .mul | .sub | .div => 0
  | _ => 1

def Op.ok (ts : List Nat) (arity : Nat) : Op → Bool
  | .lit x n => decide (x ≥ arity ∧ ts[x]? = some 0 ∧ n < 2^63)
  | .copy x y => decide (x ≥ arity ∧ ts[x]? = some 0 ∧ ts[y]? = some 0)
  | .bin o x y z => decide (x ≥ arity ∧ ts[x]? = some o.type ∧
      ts[y]? = some 0 ∧ ts[z]? = some 0)
  | .load x y | .alloc x y => decide (arity = 2 ∧ x ≥ arity ∧ ts[x]? = some 0 ∧ ts[y]? = some 0)
  | .call x f y => decide (arity = 2 ∧ f = 0 ∧ x ≥ arity ∧ ts[x]? = some 0 ∧ ts[y]? = some 0)
  | .store x y => decide (arity = 2 ∧ ts[x]? = some 0 ∧ ts[y]? = some 0)
  | .pay => false

def Exit.ok (ts : List Nat) (n : Nat) : Exit → Bool
  | .ret x => decide (ts[x]? = some 0)
  | .jump x => decide (x < n)
  | .loop x y z => decide (ts[x]? = some 1 ∧ y < n ∧ z < n)
  | .branch x y z m => decide (ts[x]? = some 1 ∧ y < n ∧ z < n ∧ m ≤ n)

def Fn.wf (f : Fn) (arity : Nat) : Bool :=
  decide (f.slots.take arity = List.replicate arity 0 ∧ f.slots.length ≤ 256 ∧
    0 < f.blocks.length ∧ f.blocks.length ≤ 64) &&
  f.slots.all (· ≤ 2) && f.blocks.all (fun b =>
    b.ops.all (Op.ok f.slots arity) && b.exit.ok f.slots f.blocks.length)

def inject : Op → List Op
  | .call x f y => [.pay,.call x f y]
  | op => [op]

def Block.meter (b : Block) : Block :=
  let xs := b.ops.flatMap inject
  {b with ops := match b.exit with | .loop .. => xs ++ [.pay] | _ => xs}

def Fn.meter (f : Fn) : Fn := {f with blocks := f.blocks.map Block.meter}

-- A deliberately strict arithmetic domain. No signed-negative operand,
-- wrapping result, uninitialized read or zero divisor can be used to
-- discharge a callee obligation.
def compute (o : Binary) (a b : Nat) : Option Nat := do
  guard (a < 2^63 ∧ b < 2^63)
  match o with
  | .add => guard (a+b < 2^63); return a+b
  | .sub => guard (b ≤ a); return a-b
  | .mul => guard (a*b < 2^63); return a*b
  | .div => guard (b ≠ 0); return a/b
  | .lt => return if a < b then 1 else 0
  | .ge => return if a ≥ b then 1 else 0
  | .le => return if a ≤ b then 1 else 0
  | .gt => return if a > b then 1 else 0
  | .eq => return if a = b then 1 else 0

abbrev Regs := Nat → Option Nat
def put (r : Regs) (x v : Nat) : Regs := fun i => if i = x then some v else r i

def evaluate (r : Regs) : Op → Option Regs
  | .lit x n => if n < 2^63 then some (put r x n) else none
  | .copy x y => do return put r x (← r y)
  | .bin o x y z => do return put r x (← compute o (← r y) (← r z))
  | _ => none

def execute (f : Fn) : Nat → Nat → Regs → Option Nat
  | 0,_,_ => none
  | k+1,pc,r => do
    let b ← f.blocks[pc]?
    let s ← b.ops.foldlM evaluate r
    match b.exit with
    | .ret x => s x
    | .jump j => execute f k j s
    | .branch x y z _ => execute f k (if (← s x) = 0 then z else y) s
    | .loop .. => none

def invoke (f : Fn) (x : Nat) := execute f 24 0 (put (fun _ => none) 0 x)

def domain (t : Tool) : Nat := if t.encoder then 64 else 256
def summary (t : Tool) (x : Nat) : Nat :=
  if t.encoder then (digit x).val else index (Fin.ofNat 256 x)

def implements (t : Tool) (f : Fn) :=
  (List.range (domain t)).all fun x => decide (invoke f x = some (summary t x))

theorem callee {t f} (checked : implements t f = true) (x : Nat) (pre : x < domain t) :
    invoke f x = some (summary t x) :=
  of_decide_eq_true (List.all_eq_true.mp checked x (List.mem_range.mpr pre))

end Codec.Air
