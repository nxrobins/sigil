import CsvRead.Program

namespace CsvRead

abbrev Memory := Nat → Option UInt8
abbrev Locals := Nat → Int
abbrev Reads := List (Nat × UInt8)

structure Frame where
  locals : Locals
  stack : List Int := []
  reads : Reads := []

def Frame.push (f : Frame) (v : Int) := {f with stack := v :: f.stack}
def Frame.assign (f : Frame) (x : Nat) (v : Int) :=
  {f with locals := fun y => if y = x then v else f.locals y}

def bit (test : Prop) [Decidable test] : Int := if test then 1 else 0

/-- Signed representatives on this fragment. Fail on any unproved arithmetic
    range or negative dividend. The sole divisor must be strictly positive.
    Narrowing must preserve the address. Loads are unsigned and tracked in reverse. -/
def numeric (f : Frame) (v : Int) : Option Frame :=
  if 0 ≤ v ∧ v < 9223372036854775808 then some (f.push v) else none

def doOp (mem : Memory) (op : Op) (f : Frame) : Option Frame :=
  match op,f.stack with
  | .get i,_ => some (f.push (f.locals i))
  | .num n,_ => numeric f n
  | .set i,x::xs => some ({f with stack := xs}.assign i x)
  | .lt,y::x::xs => some ({f with stack := xs}.push (bit (x < y)))
  | .eq,y::x::xs => some ({f with stack := xs}.push (bit (x = y)))
  | .eqz,x::xs => some ({f with stack := xs}.push (bit (x = 0)))
  | .add,y::x::xs => numeric {f with stack := xs} (x+y)
  | .mul,y::x::xs => numeric {f with stack := xs} (x*y)
  | .sub,y::x::xs => numeric {f with stack := xs} (x-y)
  | .div,y::x::xs =>
    if 0 < y ∧ 0 ≤ x then numeric {f with stack := xs} (x/y) else none
  | .wrap,x::_ | .extend,x::_ => if 0 ≤ x ∧ x < 4294967296 then some f else none
  | .load,x::xs => do
    let b ← mem x.toNat
    return {f with stack := (b.toNat : Int)::xs, reads := (x.toNat,b)::f.reads}
  | _,_ => none

def execute (mem : Memory) : Segment → Frame → Option Frame
  | [],f => some f
  | i::is,f => (doOp mem i f).bind (execute mem is)

def test (mem : Memory) (ops : Segment) (f : Frame) : Option (Bool × Frame) := do
  let g ← execute mem ops f
  let [v] := g.stack | none
  return (v != 0,{g with stack := []})

def Tree.run (mem : Memory) : Tree → Frame → Option Frame
  | .leaf ops, f => execute mem ops f
  | .test ops a b, f => do
    let (yes,g) ← CsvRead.test mem ops f
    if yes then a.run mem g else b.run mem g

def empty : Memory := fun _ => none
def initial (len : Nat) : Frame :=
  ⟨fun i => if i = 0 then 1024 else if i = 1 then ↑len else 0, [], []⟩

/-- Import 2 consumes the two original i32 arguments, before any debit. -/
def call (len : Nat) : Option (Int × Int × Frame) := do
  let f ← execute empty arguments (initial len)
  let [n,p] := f.stack | none
  return (p,n,{f with stack := []})

def returned (f : Frame) (ops : Segment) : Option (Int × Reads) := do
  let g ← execute empty ops f
  let [v] := g.stack | none
  return (v,g.reads)

/-- The only cooperative fuel import has the constant argument one. The
    less-than comparison is computed even on refused iterations. -/
inductive Tick where
  | refused (reads : Reads)
  | done (packed : Int) (reads : Reads)
  | next (frame : Frame)

def tick (d : Reader) (mem : Memory) (f : Frame) (budget : Nat) : Option Tick := do
  let g ← execute mem checkIndex f
  if budget = 0 then return .refused g.reads
  let (exit,h) ← test mem exitTest g
  if exit then
    let (value,rs) ← returned h pack
    return .done value rs
  let marked ← (update d).run mem h
  return .next (← execute mem advance marked)

inductive Stop where
  | exhausted
  | result (raw : Int)
  deriving DecidableEq, Repr

structure Observation where
  stop : Stop
  spent : Nat
  reads : Reads
  deriving DecidableEq, Repr

def Observation.paid (o : Observation) := {o with spent := o.spent + 1}

def loop (d : Reader) (mem : Memory) : Nat → Frame → Option Observation
  | 0,f => do
    let .refused rs ← tick d mem f 0 | none
    return ⟨.exhausted,0,rs⟩
  | b+1,f => do
    match ← tick d mem f (b+1) with
    | .done v rs => return ⟨.result v,1,rs⟩
    | .next g => return (← loop d mem b g).paid
    | .refused _ => none

def guest (d : Reader) (mem : Memory) (len : Nat) (value : Int)
    (budget : Nat) : Option Observation := do
  let (p,n,f) ← call len
  guard (p = 1024 ∧ n = ↑len)
  let (bad,g) ← test empty isError (f.push value)
  if bad then
    let (v,rs) ← returned g forward
    return ⟨.result v,0,rs⟩
  loop d mem budget (← execute empty unpack g)

end CsvRead
