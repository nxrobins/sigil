import CodecWasm.Emit

namespace CodecWasm
open Functional.Wasm (Kind)

abbrev Word := BitVec 64
def word (v : Nat) := BitVec.ofNat 64 v

inductive Val where
  | i32 (v : BitVec 32)
  | i64 (v : Word)
deriving DecidableEq, Repr

abbrev Locals := Nat → Option Val
abbrev Stack := List Val

structure Label where
  normal : Code
  branch : Code
deriving DecidableEq, Repr

structure PC where
  code : Code
  labels : List Label
deriving DecidableEq, Repr

def jump (d : Nat) (labels : List Label) : Option PC :=
  match labels.drop d with
  | [] => none
  | l::rest => some ⟨l.branch,rest⟩

def writeLocal (r : Locals) (i : Nat) (v : Val) : Locals :=
  fun j => if j = i then some v else r j

def bit (b : Bool) : Val := .i32 (if b then 1 else 0)

def zero : Kind → Val
  | .i32 => .i32 0
  | .i64 => .i64 0

-- A fresh pure function frame. The caller saves its entire continuation.
structure Frame where
  pc : PC
  locals : Locals
  stack : Stack

def enter (f : Body) (a : Word) : Frame :=
  ⟨⟨f.code,[]⟩,fun i => match i with
    | 0 => some (.i64 a)
    | j+1 => f.locals[j]?.map zero,[]⟩

-- For these helpers only. No import, nested call, loop, memory or
-- unsupported instruction can be treated as a successful reduction.
def reduce (s : Frame) : Option (Sum Word Frame) :=
  let p := s.pc
  let r := s.locals
  match p.code,p.labels,s.stack with
  | .stop,l::tail,[] => some (.inr ⟨⟨l.normal,tail⟩,r,[]⟩)
  | .cond y n k,ls,[.i32 a] =>
    some (.inr ⟨⟨if a = 0 then n else y,⟨k,k⟩::ls⟩,r,[]⟩)
  | .op i k,ls,stack =>
    let next := fun t => some (Sum.inr (α := Word) (Frame.mk ⟨k,ls⟩ r t))
    match i,stack with
    | .get j,t => do next ((← r j)::t)
    | .set j,v::t =>
      if (r j).isSome then some (.inr ⟨⟨k,ls⟩,writeLocal r j v,t⟩) else none
    | .long n,t => next (.i64 (word n)::t)
    | .add,.i64 b::.i64 a::t => next (.i64 (a+b)::t)
    | .sub,.i64 b::.i64 a::t => next (.i64 (a-b)::t)
    | .ltS,.i64 b::.i64 a::t => next (bit (a.slt b)::t)
    | .geS,.i64 b::.i64 a::t => next (bit (!a.slt b)::t)
    | .leS,.i64 b::.i64 a::t => next (bit (!b.slt a)::t)
    | .eq,.i64 b::.i64 a::t => next (bit (a == b)::t)
    | .ret,[.i64 v] => some (.inl v)
    | _,_ => none
  | _,_,_ => none

def complete : Nat → Frame → Option (Nat × Word)
  | 0,_ => none
  | n+1,s => do
    match ← reduce s with
    | .inl y => return (1,y)
    | .inr q =>
      let (k,y) ← complete n q
      return (k+1,y)

end CodecWasm
