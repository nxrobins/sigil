import Functional.Wasm.Instantiation

/- Nested administrative instructions for the numeric pilot. A label
   surrounds a sequence and is itself followed by its enclosing suffix.
   The values preceding an active label are empty in this fragment.
   Within a sequence the last value is at the head of the stack. -/
namespace Functional.Wasm.Spec.Context

open Instantiation

structure Scope where
  arity : Nat
  restart : Option Code
  after : Code

def Scope.resume (l : Scope) : Code :=
  match l.restart with
  | none => l.after
  | some b => .loop b l.after

def outer : Scope := ⟨1,none,.stop⟩

inductive Term where
  | plain (vs : Stack) (c : Code)
  | label (scope : Scope) (inside : Term)
  | reference (address : Nat) (type : Linking.Definition) (vs : Stack) (k : Code)
  | trap (vs : Stack) (k : Code)

/-- Constants are already values in an instruction sequence. Moving
    the boundary of the initial value prefix is not a Wasm step. -/
def pack (vs : Stack) : Code → Term
  | .op (.const32 n) k => pack (.i32 (BitVec.ofNat 32 n) :: vs) k
  | .op (.const64 n) k => pack (.i64 (BitVec.ofNat 64 n) :: vs) k
  | c => .plain vs c

inductive Action where
  | step (term : Term) (locals : Stack) (credit : Nat) (events : List Event)
  | values (vs : Stack)
  | branch (depth : Nat)
  | returning (v : Word)
  | abort
  | unsupported

/-- The store is immutable during guest execution. The debit meter is
    the sole mutable host field. Code and memory belong to this instance. -/
abbrev World := Instantiation.Store

def memory (s : World) (a : Nat) : Option UInt8 := do
  let m ← s.mems[← owner.mems[0]?]?
  m.read a

def direct (s : World) (x : Nat) (vs : Stack) (k : Code) (ls : Stack)
    (f : Nat) (tr : List Event) : Action :=
  match owner.funcs[x]? with
  | none => .unsupported
  | some a => match s.funcs[a]? with
    | none => .unsupported
    | some fi => .step (.reference a fi.type vs k) ls f tr

/-- The embedding returns RES with empty values or TRAP. It cannot
    return BOT. Only a unit debit at the expected host binding is in scope.
    The value prefix below the argument and the suffix survive a refused
    call until the separate trap-instrs reduction. -/
def response (s : World) (a : Nat) (vs : Stack) (k : Code) (ls : Stack)
    (f : Nat) (tr : List Event) : Action :=
  match s.funcs[a]? with
  | some ⟨dt,.host "sigil" "fuel_decrement"⟩ =>
    match Linking.expand dt, vs with
    | some ⟨[.i32],[]⟩, .i32 v :: rest =>
      if v = 1 then
        match f with
        | 0 => .step (.trap rest k) ls 0 tr
        | n+1 => .step (pack rest k) ls n (.debit :: tr)
      else .unsupported
    | _, _ => .unsupported
  | _ => .unsupported

open Equation

/-- Scalar rules use the same extracted arithmetic as the focused
    machine. Branch, return and trap signals are redexes for the
    surrounding label or frame. They do not consume a step here. -/
def atom (s : World) (i : Inst) (k : Code) (vs ls : Stack)
    (f : Nat) (tr : List Event) : Action :=
  let put := fun xs => Action.step (pack xs k) ls f tr
  match i, vs with
  | .get x, v => match ls[x]? with
    | some a => put (a :: v)
    | none => .unsupported
  | .set x, a :: v =>
    if x < ls.length then .step (pack v k) (ls.set x a) f tr else .unsupported
  | .add, .i64 b :: .i64 a :: v =>
    put (.i64 (BitVec.ofNat 64 (iadd.run size64 a.toNat b.toNat inert).toNat) :: v)
  | .mul, .i64 b :: .i64 a :: v =>
    put (.i64 (BitVec.ofNat 64 (imul.run size64 a.toNat b.toNat inert).toNat) :: v)
  | .ltS, .i64 b :: .i64 a :: v =>
    put (truth (ilt.run size64 a.toNat b.toNat signedValue) :: v)
  | .eq, .i64 b :: .i64 a :: v => put (truth (ieq.run size64 a.toNat b.toNat inert) :: v)
  | .eqz, .i32 a :: v => put (truth (ieqz.run size32 a.toNat 0 inert) :: v)
  | .wrap, .i64 a :: v => put (.i32 (BitVec.ofNat 32 (Builtin.wrap size32 a.toNat)) :: v)
  | .extend, .i32 a :: v =>
    put (.i64 (BitVec.ofNat 64 (Builtin.extendU size32 a.toNat Builtin.scalar32)) :: v)
  | .load8, .i32 a :: v =>
    match Builtin.read8 (memory s) a.toNat with
    | some (b,x) => .step (pack (.i32 x :: v) k) ls f (.read a.toNat b :: tr)
    | none => .unsupported
  | .call x, v => direct s x v k ls f tr
  | .brIf d, [.i32 a] => .step (pack [] (if taken a then .op (.br d) k else k)) ls f tr
  | .br d, [] => .branch d
  | .ret, [.i64 a] => .returning a
  | _, _ => .unsupported

def plain (s : World) (vs ls : Stack) (f : Nat) (tr : List Event) : Code → Action
  | .stop => .values vs
  | .op i k => atom s i k vs ls f tr
  | .block b k => if vs.isEmpty then
      .step (.label ⟨blockArity 0 0,blockContinuation b,k⟩ (pack [] b)) ls f tr
    else .unsupported
  | .loop b k => if vs.isEmpty then
      .step (.label ⟨loopArity 0 0,loopContinuation b,k⟩ (pack [] b)) ls f tr
    else .unsupported
  | .cond t e k => match vs with
    | [.i32 a] => .step (pack [] (.block (selectArm a t e) k)) ls f tr
    | _ => .unsupported

/-- Interpret one label, including its own continuation and any
    instructions that follow it. Exiting normally skips loop restart.
    A nonzero branch discards only the current label and its body. -/
def under (l : Scope) (ls : Stack) (f : Nat) (tr : List Event) : Action → Action
  | .step t ls' f' tr' => .step (.label l t) ls' f' tr'
  | .values vs => .step (pack vs l.after) ls f tr
  | .branch 0 =>
    if l.arity = 0 then .step (pack [] l.resume) ls f tr else .unsupported
  | .branch (n+1) => .step (pack [] (.op (.br (outerDepth (n+1))) l.after)) ls f tr
  | .returning v => .step (pack [.i64 v] (.op .ret l.after)) ls f tr
  | .abort => .step (.trap [] l.after) ls f tr
  | .unsupported => .unsupported

def inspect (s : World) (ls : Stack) (f : Nat) (tr : List Event) : Term → Action
  | .plain vs c => plain s vs ls f tr c
  | .reference a _ vs k => response s a vs k ls f tr
  | .trap vs k =>
    if discard (!vs.isEmpty) (decide (k ≠ .stop)) then .step (.trap [] .stop) ls f tr
    else .abort
  | .label l t => under l ls f tr (inspect s ls f tr t)

inductive Phase where
  | frame (ls : Stack) (t : Term)
  | done (r : Result)
  | invalid

structure Machine where
  phase : Phase
  credit : Nat
  events : List Event

def frame (f : Nat) (tr : List Event) : Action → Machine
  | .step t ls f' tr' => ⟨.frame ls t,f',tr'⟩
  | .returning v | .values [.i64 v] => ⟨.done (.returned v),f,.returned v :: tr⟩
  | .abort => ⟨.done .exhausted,f,tr⟩
  | _ => ⟨.invalid,f,tr⟩

def tick (s : World) : Machine → Machine
  | ⟨.frame ls t,f,tr⟩ => frame f tr (inspect s ls f tr t)
  | m => m

def startAt (fn : Body) (xs : Array UInt8) (b : Nat) : Machine :=
  let args := [Value.i64 (Pilot.word base),.i64 (Pilot.word xs.size)]
  ⟨.frame (args ++ fn.locals.map zero) (.label outer (pack [] fn.code)),b,[]⟩

def run (s : World) (m : Machine) : Nat → Machine
  | 0 => m
  | n+1 => tick s (run s m n)

def history (s : Subject) (xs : Array UInt8) (b : Nat) : Nat → Machine :=
  run (staged (body s) xs) (startAt (body s) xs b)

end Functional.Wasm.Spec.Context
