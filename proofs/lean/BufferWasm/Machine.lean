import BufferWasm.Binary
import BufferCore.Machine

namespace BufferWasm
open BufferCore (Word Event)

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

/-- One installed page. The host maintains the mathematical value of its
    bump global. Unlike AIR, loads can read zero-initialized unused bytes
    and stores can target any in-page byte, even an input location. -/
structure Store where
  page : Nat → UInt8
  bump : Nat
  credit : Nat
  log : List Event

def install (xs : Array UInt8) (budget : Nat) : Store :=
  ⟨fun i => if i < 1024 then 0 else xs[i-1024]?.getD 0,1024+xs.size,budget,[]⟩

def Store.read (w : Store) (a : Nat) : Store :=
  {w with log := .read a (w.page a) :: w.log}

def Store.write (w : Store) (a : Nat) (v : UInt8) : Store :=
  {w with page := fun j => if j = a then v else w.page j, log := .write a v :: w.log}

def Store.alloc (w : Store) (n : Nat) : Store :=
  {w with bump := w.bump+n,log := .alloc w.bump n :: w.log}

inductive Result where
  | returned (v : Word)
  | exhausted
  | trap
  | forbidden (index : Nat)
deriving DecidableEq, Repr

inductive VM where
  | live (pc : PC) (locals : Locals) (stack : Stack) (store : Store)
  | halt (result : Result) (store : Store)

def VM.store : VM → Store
  | .live _ _ _ w | .halt _ w => w

def writeLocal (r : Locals) (i : Nat) (v : Val) : Locals :=
  fun j => if j = i then some v else r j

def bit (b : Bool) : Val := .i32 (if b then 1 else 0)

def branch (d : Nat) (ls : List Label) (r : Locals) (w : Store) : VM :=
  match jump d ls with
  | some p => .live p r [] w
  | none => .halt .trap w

def action (i : Ins) (p : PC) (r : Locals) (s : Stack) (w : Store) : VM :=
  let next := fun t => VM.live p r t w
  let trap := VM.halt .trap w
  match i,s with
  | .get j,t => match r j with
    | some v => next (v::t)
    | none => trap
  | .set j,v::t =>
    if (r j).isSome then .live p (writeLocal r j v) t w else trap
  | .int n,t => next (.i32 (BitVec.ofNat 32 n)::t)
  | .long n,t => next (.i64 (BitVec.ofNat 64 n)::t)
  | .add,.i64 b::.i64 a::t => next (.i64 (a+b)::t)
  | .mul,.i64 b::.i64 a::t => next (.i64 (a*b)::t)
  | .sub,.i64 b::.i64 a::t => next (.i64 (a-b)::t)
  | .ltS,.i64 b::.i64 a::t => next (bit (a.slt b)::t)
  | .geS,.i64 b::.i64 a::t => next (bit (!a.slt b)::t)
  | .leS,.i64 b::.i64 a::t => next (bit (!b.slt a)::t)
  | .eqz,.i32 a::t => next (bit (a == 0)::t)
  | .wrap,.i64 a::t => next (.i32 (a.truncate 32)::t)
  | .extend,.i32 a::t => next (.i64 (a.zeroExtend 64)::t)
  | .load8,.i32 a::t =>
    if a.toNat < 65536 then
      .live p r (.i32 (BitVec.ofNat 32 (w.page a.toNat).toNat)::t) (w.read a.toNat)
    else trap
  | .store8,.i64 v::.i32 a::t =>
    if a.toNat < 65536 then .live p r t (w.write a.toNat (UInt8.ofNat v.toNat)) else trap
  | .call 0,.i32 a::t =>
    if a ≠ 1 then trap else
    if w.credit = 0 then .halt .exhausted {w with log := .refused::w.log}
    else .live p r t {w with credit := w.credit-1,log := .debit::w.log}
  | .call 4,.i32 n::t =>
    if n.toNat < 2^31 ∧ w.bump+n.toNat ≤ 65536 then
      .live p r (.i32 (BitVec.ofNat 32 w.bump)::t) (w.alloc n.toNat)
    else trap
  | .call j,_ => .halt (.forbidden j) w
  | .br d,[] => branch d p.labels r w
  | .brIf d,[.i32 a] => if a = 0 then next [] else branch d p.labels r w
  | .ret,[.i64 v] => .halt (.returned v) {w with log := .returned v::w.log}
  | _,_ => trap

def step : VM → VM
  | .live ⟨c,ls⟩ r s w =>
    match c,ls,s with
    | .stop,l::rest,[] => .live ⟨l.normal,rest⟩ r [] w
    | .block b k,_,[] => .live ⟨b,⟨k,k⟩::ls⟩ r [] w
    | .loop b k,_,[] => .live ⟨b,⟨k,c⟩::ls⟩ r [] w
    | .cond y n k,_,[.i32 a] => .live ⟨if a = 0 then n else y,⟨k,k⟩::ls⟩ r [] w
    | .op i k,_,_ => action i ⟨k,ls⟩ r s w
    | _,_,_ => .halt .trap w
  | t => t

def walk : Nat → VM → VM
  | 0,s => s
  | n+1,s => walk n (step s)

theorem compose (m n : Nat) (s : VM) : walk (m+n) s = walk n (walk m s) := by
  induction m generalizing s with
  | zero => simp [walk]
  | succ m ih => rw [Nat.succ_add,walk,walk,ih]

theorem halted (n : Nat) (z : Result) (w : Store) : walk n (.halt z w) = .halt z w := by
  induction n with
  | zero => rfl
  | succ _ ih => exact ih

end BufferWasm
