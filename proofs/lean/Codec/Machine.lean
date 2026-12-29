import Codec.Link

namespace Codec.Air

inductive Event where
  | debit | refused | call (arg result : Nat) | alloc (atPtr size : Nat)
  | read (atPtr : Nat) (v : Byte) | write (atPtr : Nat) (v : Byte) | returned (v : Nat)
deriving DecidableEq, Repr

inductive Phase where
  | live (pc : Nat) | done (v : Nat) | exhausted | fault | noSpace
deriving DecidableEq, Repr

-- This profile only reads from the input and only writes to the
-- single fresh buffer. Enforce these as dynamic obligations.
structure Store where
  input : Array Byte
  output : Option (Array (Option Byte))
  credit : Nat
  log : List Event
deriving DecidableEq, Repr

def Store.base (s : Store) := 1024+s.input.size

structure State where
  phase : Phase
  regs : Regs
  world : Store

def begin (xs : Array Byte) (budget : Nat) : State :=
  ⟨.live 0,put (put (fun _ => none) 0 1024) 1 xs.size,⟨xs,none,budget,[]⟩⟩

def fault (s : State) : State := {s with phase := .fault}

def charge (s : State) : State :=
  match s.phase with
  | .live _ =>
    if s.world.credit = 0 then
      {s with phase := .exhausted,world.log := .refused::s.world.log}
    else
      {s with world.credit := s.world.credit-1,world.log := .debit::s.world.log}
  | _ => s

abbrev Target := Nat → Option Nat

-- Both interpretations require the helper's precondition. Reaching
-- a bad argument is an explicit fault even if the callee could return.
def checkedCall (t : Tool) (impl : Target) (x : Nat) :=
  if x < domain t then impl x else none

def real (t : Tool) : Target := checkedCall t (invoke (helper t))
def spec (t : Tool) : Target := checkedCall t (fun x => some (summary t x))

theorem agree (t : Tool) : real t = spec t := by
  funext x
  unfold real spec checkedCall
  split
  · exact summary_ok _ _ ‹_›
  · rfl

def act (call : Target) (s : State) (op : Op) : State :=
  match s.phase with
  | .live _ =>
    let r := s.regs
    let w := s.world
    match op with
    | .pay => charge s
    | .call d f a =>
      match r a with
      | some v =>
        match f,call v with
        | 0,some y => {s with regs := put r d y,world.log := .call v y :: w.log}
        | _,_ => fault s
      | none => fault s
    | .alloc d a =>
      match r a,w.output with
      | some n,none =>
        if w.base+n ≤ 65536 then
          {s with
            regs := put r d w.base
            world.output := some (Array.replicate n none)
            world.log := .alloc w.base n :: w.log}
        else {s with phase := .noSpace}
      | _,_ => fault s
    | .load d a =>
      match r a with
      | some p =>
        if p ≥ 1024 then
          match w.input[p-1024]? with
          | some v => {s with regs := put r d v.val,world.log := .read p v :: w.log}
          | none => fault s
        else fault s
      | none => fault s
    | .store a b =>
      match r a,r b,w.output with
      | some p,some x,some ys =>
        if w.base ≤ p ∧ p-w.base < ys.size ∧ x < 256 then
          let v := Fin.ofNat 256 x
          {s with
            world.output := some (ys.setIfInBounds (p-w.base) (some v))
            world.log := .write p v :: w.log}
        else fault s
      | _,_,_ => fault s
    | other =>
      match evaluate r other with
      | some updated => {s with regs := updated}
      | none => fault s
  | _ => s

def finish (s : State) (e : Exit) : State :=
  match s.phase with
  | .live _ =>
    match e with
    | .ret x =>
      match s.regs x with
      | some v => {s with phase := .done v,world.log := .returned v::s.world.log}
      | none => fault s
    | .jump b => {s with phase := .live b}
    | .branch x y z _ | .loop x y z =>
      match s.regs x with
      | some v => {s with phase := .live (if v = 0 then z else y)}
      | none => fault s
  | _ => s

def perform (call : Target) (implicitFuel : Bool) (s : State) (op : Op) :=
  match implicitFuel,op with
  | true,.call .. => act call (charge s) op
  | _,_ => act call s op

def block (call : Target) (m : Bool) (s : State) (b : Block) :=
  let u := b.ops.foldl (perform call m) s
  match m,b.exit with
  | true,.loop .. => finish (charge u) b.exit
  | _,_ => finish u b.exit

def step (call : Target) (m : Bool) (p : Fn) (s : State) :=
  match s.phase with
  | .live k =>
    match p.blocks[k]? with
    | some b => block call m s b
    | none => fault s
  | _ => s

def run (call : Target) (m : Bool) (p : Fn) : Nat → State → State
  | 0,s => s
  | n+1,s => run call m p n (step call m p s)

-- A successful return requires the proper high pointer, low length and
-- initialized cells for every exposed byte. Empty payloads are allowed.
def readResult (s : State) : Option Bytes := do
  let .done v := s.phase | none
  let ys ← s.world.output
  let n := v % 2^32
  guard (v < 2^63 ∧ v / 2^32 = s.world.base ∧ n ≤ ys.size)
  (ys.toList.take n).mapM id

end Codec.Air
