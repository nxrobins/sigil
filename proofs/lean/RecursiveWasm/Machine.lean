import RecursiveWasm.Binary

namespace RecursiveWasm
open CodecWasm
open RecursiveCalls
open DirectCalls

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

open Codec (Byte Bytes)

-- Calls 8 and 9 save a full caller. Only a successful return pushes a
-- word on its stack. A refused debit never pops the outstanding frames.
structure SavedFrame where
  target : Nat
  continuation : Frame

abbrev Callers := List SavedFrame

inductive State where
  | live (frame : Frame) (saved : Callers) (credit : Nat)
  | done (v : Word) (credit : Nat)
  | exhausted (saved : Callers) (atDebit : Frame)
  | trap

inductive Event where
  | quiet
  | read (ptr : Nat) (value : Byte)
  | paid
  | refused
  | enter (index : Nat) (arg : Nat)
  | leave (index : Nat) (result : Nat)
  | returned (v : Nat)
deriving DecidableEq, Repr

-- A tick records the active depth immediately before one instruction.
abbrev Tick := Nat × Event
abbrev Tape := List Tick
abbrev Page := Nat → Byte

def install (xs : Bytes) : Page := fun a =>
  if a < 1024 then 0 else xs[a-1024]?.getD 0

def resume (f : Frame) (v : Word) := {f with stack := .i64 v :: f.stack}

def pop (saved : Callers) (v : Word) (b : Nat) : Event × State :=
  match saved with
  | [] => (.returned v.toNat,.done v b)
  | caller::rest =>
    (.leave caller.target v.toNat,.live (resume caller.continuation v) rest b)

def push (body : Body) (i : Nat) (a : Word) (cont : Frame) (saved : Callers) (b : Nat) :
    Event × State :=
  (.enter i a.toNat,.live (enter body a) (⟨i,cont⟩::saved) b)

def advanceFrame (f : Frame) (k : Code) (t : Stack) : Frame :=
  ⟨⟨k,f.pc.labels⟩,f.locals,t⟩

-- Reuse scalar, local and structured reductions of the fixed core.
-- Unimplemented imports, malformed operations and memory faults trap.
def instruction (m : Module) (page : Page) (f : Frame) (saved : Callers) (b : Nat) :
    Event × State :=
  let next := fun k t => (Event.quiet,State.live (advanceFrame f k t) saved b)
  let err := (Event.quiet,State.trap)
  match f.pc.code,f.stack with
  | .op (.int n) k,t => next k (.i32 (BitVec.ofNat 32 n)::t)
  | .op .mul k,.i64 y::.i64 x::t => next k (.i64 (x*y)::t)
  | .op .wrap k,.i64 v::t => next k (.i32 (v.truncate 32)::t)
  | .op .extend k,.i32 v::t => next k (.i64 (v.zeroExtend 64)::t)
  | .op .load8 k,.i32 a::t =>
    if a.toNat < 65536 then
      let x := page a.toNat
      (.read a.toNat x,.live (advanceFrame f k (.i32 (BitVec.ofNat 32 x.val)::t)) saved b)
    else err
  | .op (.call 0) k,.i32 n::t =>
    if n ≠ 1 then err else
    match b with
    | 0 => (.refused,.exhausted saved f)
    | n+1 => (.paid,.live (advanceFrame f k t) saved n)
  | .op (.call 8) k,.i64 a::t => push m.even 8 a (advanceFrame f k t) saved b
  | .op (.call 9) k,.i64 a::t => push m.odd 9 a (advanceFrame f k t) saved b
  | _,_ =>
    match reduce f with
    | some (.inl y) => pop saved y b
    | some (.inr g) => (.quiet,.live g saved b)
    | none => err

def tick (m : Module) (p : Page) : State → Option (Tick × State)
  | .live f s b =>
    let (e,z) := instruction m p f s b
    some ((s.length+1,e),z)
  | _ => none

def start (m : Module) (n b : Nat) : State :=
  .live ⟨⟨m.main.code,[]⟩,fun i =>
    match i with
    | 0 => some (.i64 (word 1024))
    | 1 => some (.i64 (word n))
    | j+2 => m.main.locals[j]?.map zero,[]⟩ [] b

def steps (m : Module) (p : Page) : Nat → State → State × Tape
  | 0,s => (s,[])
  | n+1,s =>
    match tick m p s with
    | none => (s,[])
    | some (e,z) =>
      let (t,tail) := steps m p n z
      (t,e::tail)

def Follows (m : Module) (p : Page) (s : State) (xs : Tape) (t : State) :=
  steps m p xs.length s = (t,xs)

def Running : State → Prop
  | .live .. => True
  | _ => False

end RecursiveWasm
