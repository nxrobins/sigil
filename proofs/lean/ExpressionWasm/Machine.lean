import ExpressionWasm.Binary

namespace ExpressionWasm
open Expressions.Air
open BufferCore (State World Heap Event Regs Phase put finish Legal Protected Exit word base
  invalid assign Bin Sections Ty Word Failed start)
open BufferWasm (Val Locals Stack Store Result memory locals initialLocals install kind value
  initial_locals initial_store local_read bit)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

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

inductive VM where
  | live (pc : PC) (locals : Locals) (stack : Stack) (store : Store)
  | halt (result : Result) (store : Store)

def VM.store : VM → Store
  | .live _ _ _ w | .halt _ w => w

def branch (d : Nat) (ls : List Label) (r : Locals) (w : Store) : VM :=
  match jump d ls with
  | some p => .live p r [] w
  | none => .halt .trap w

-- Scalar, memory and host instructions use the existing single-function
-- semantics with an empty continuation. Only the consuming transition
-- reinstalls the actual continuation. Branches use the real label stack.
def resume (p : PC) : BufferWasm.VM → VM
  | .live _ r s w => .live p r s w
  | .halt z w => .halt z w

def scalar (i : Num) (a b : Word) : Option Val :=
  match i with
  | .eq => some (bit (a == b))
  | .gtS => some (bit (b.slt a))
  | .and => some (.i64 (a &&& b))
  | .or => some (.i64 (a ||| b))
  | .shrS => some (.i64 (a.sshiftRight (b.toNat % 64)))
  | .divS =>
    if b = 0 ∨ (a = 0x8000000000000000 ∧ b = -1) then none else some (.i64 (a.sdiv b))
  | .remS => if b = 0 then none else some (.i64 (a.srem b))

def blank : BufferWasm.PC := ⟨.stop,[]⟩

def action (i : Ins) (p : PC) (r : Locals) (s : Stack) (w : Store) : VM :=
  match i with
  | .basic (.br d) => match s with
    | [] => branch d p.labels r w
    | _ => .halt .trap w
  | .basic (.brIf d) => match s with
    | [.i32 a] => if a = 0 then .live p r [] w else branch d p.labels r w
    | _ => .halt .trap w
  | .basic op => resume p (BufferWasm.action op blank r s w)
  | .numeric o => match s with
    | .i64 b :: .i64 a :: t => match scalar o a b with
      | some v => .live p r (v::t) w
      | none => .halt .trap w
    | _ => .halt .trap w
  | .unreachable => .halt .trap w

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

def image (ts : List Ty) (p : PC) (s : State) : VM :=
  match s.phase with
  | .live _ => .live p (locals ts s.regs) [] (memory s.world)
  | .done v => .halt (.returned v) (memory s.world)
  | .refused => .halt .exhausted (memory s.world)
  | .invalid | .noSpace => .halt .trap (memory s.world)

theorem image_store (ts p s) : (image ts p s).store = memory s.world := by
  unfold image
  split <;> rfl

def beginAt (b : Body) (xs : Array UInt8) (budget : Nat) : VM :=
  .live ⟨b.code,[]⟩ (initialLocals xs b.locals) [] (install xs budget)


end ExpressionWasm
