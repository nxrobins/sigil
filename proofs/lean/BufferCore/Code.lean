import Std

/- A separate observation language for three allocating tools. Its sorted
   block table is indexed by the compiler's dense block ID. This is not
   a v1 artifact, certificate, launch request or signed pilot extension. -/
namespace BufferCore

abbrev Word := BitVec 64
def word (n : Nat) : Word := BitVec.ofNat 64 n
def base : Nat := 1024

inductive Ty where
  | num | flag | unit
deriving DecidableEq, Repr

inductive Bin where
  | add | mul | sub | lt | ge | le
deriving DecidableEq, Repr

inductive Op where
  | lit (dst : Nat) (w : Word)
  | copy (dst src : Nat)
  | bin (op : Bin) (dst lhs rhs : Nat)
  | load (dst ptr : Nat)
  | store (ptr value : Nat)
  | alloc (dst size : Nat)
  | pay
deriving DecidableEq, Repr

inductive Exit where
  | ret (src : Nat)
  | jump (target : Nat)
  | loop (cond body after : Nat)
  | branch (cond yes no merge : Nat)
deriving DecidableEq, Repr

structure Block where
  ops : List Op
  exit : Exit
deriving DecidableEq, Repr

structure Program where
  types : List Ty
  blocks : List Block
deriving DecidableEq, Repr

def Bin.arith : Bin → Bool
  | .add | .mul | .sub => true
  | _ => false

def Op.ok (ts : List Ty) : Op → Bool
  | .lit x _ => decide (x ≥ 2 ∧ ts[x]? = some .num)
  | .copy x y | .load x y | .alloc x y =>
    decide (x ≥ 2 ∧ ts[x]? = some .num ∧ ts[y]? = some .num)
  | .bin op x y z => decide (x ≥ 2 ∧ ts[x]? = some (if op.arith then .num else .flag) ∧
      ts[y]? = some .num ∧ ts[z]? = some .num)
  | .store x y => decide (ts[x]? = some .num ∧ ts[y]? = some .num)
  | .pay => false

def Exit.ok (ts : List Ty) (n : Nat) : Exit → Bool
  | .ret x => decide (ts[x]? = some .num)
  | .jump k => decide (k < n)
  | .branch c y z m => decide (ts[c]? = some .flag ∧ y < n ∧ z < n ∧ m ≤ n)
  | .loop c y z => decide (ts[c]? = some .flag ∧ y < n ∧ z < n)

def Program.wf (p : Program) : Bool :=
  decide (p.types.take 2 = [.num,.num] ∧ p.types.length ≤ 256 ∧
    0 < p.blocks.length ∧ p.blocks.length ≤ 64) &&
    p.blocks.all fun b => b.ops.all (Op.ok p.types) && b.exit.ok p.types p.blocks.length

def Block.meter (b : Block) : Block :=
  match b.exit with
  | .loop .. => {b with ops := b.ops ++ [.pay]}
  | _ => b

def Program.meter (p : Program) := {p with blocks := p.blocks.map Block.meter}

def Bin.tag : Bin → Nat
  | .add => 2 | .mul => 3 | .lt => 4 | .sub => 12 | .ge => 16 | .le => 17

def Op.words : Op → List Nat
  | .lit x w => [0,x,w.toNat,0,0]
  | .copy x y => [1,x,y,0,0]
  | .bin op x y z => [op.tag,x,y,z,0]
  | .load x y => [6,x,y,0,0]
  | .store x y => [15,x,y,0,0]
  | .alloc x y => [14,x,y,0,0]
  | .pay => [11,1,0,0,0]

def Exit.words : Exit → List Nat
  | .ret x => [7,x,0,0,0]
  | .jump k => [8,k,0,0,0]
  | .loop c y z => [9,c,y,z,0]
  | .branch c y z m => [10,c,y,z,m]

def Program.words (p : Program) : List Nat :=
  [0x42465501,p.types.length] ++ p.types.map (fun t =>
    match t with | .num => 0 | .flag => 1 | .unit => 2) ++
    [p.blocks.length] ++ p.blocks.flatMap fun b =>
      (b.ops.length+1) :: (b.ops.flatMap Op.words ++ b.exit.words)

structure Sections where
  a0 : List Nat
  a1 : List Nat
  a2 : List Nat

def accepts (p : Program) (s : Sections) : Bool :=
  p.wf && decide (s.a0 = p.words ∧ s.a1 = s.a0 ∧ s.a2 = p.meter.words)

theorem checked {p s} (h : accepts p s = true) :
    p.wf = true ∧ s.a0 = p.words ∧ s.a1 = s.a0 ∧ s.a2 = p.meter.words := by
  simpa only [accepts,Bool.and_eq_true,decide_eq_true_eq] using h

end BufferCore
