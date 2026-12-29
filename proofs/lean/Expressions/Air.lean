import BufferCore.Budget
import Expressions.Execution

namespace Expressions

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

namespace Air
open BufferCore (State Event Phase World Heap Regs start put Legal Protected
  invalid assign finish Coupled reduced strip Ty Exit Sections)

inductive Extra where
  | eq | gt | band | bor | shr | divS | remS
deriving DecidableEq, Repr

def Extra.tag : Extra → Nat
  | .eq => 13 | .gt => 18 | .band => 20 | .bor => 21 | .shr => 22
  | .divS => 5 | .remS => 23

def Extra.eval (x y : Word) : Extra → Option Word
  | .eq => some (if x = y then 1 else 0)
  | .gt => some (if y.slt x then 1 else 0)
  | .band => some (x &&& y)
  | .bor => some (x ||| y)
  | .shr => some (x.sshiftRight (y.toNat % 64))
  | .divS =>
    if y = 0 ∨ (x = BitVec.ofNat 64 (2^63) ∧ y = -1) then none else some (x.sdiv y)
  | .remS => if y = 0 then none else some (x.srem y)

inductive Op where
  | base (op : BufferCore.Op)
  | extra (op : Extra) (dst lhs rhs : Nat)
deriving DecidableEq, Repr

def Op.check (ts : List Ty) : Op → Bool
  | .base op => op.ok ts
  | .extra op x y z =>
    let result := if op = .eq ∨ op = .gt then Ty.flag else Ty.num
    decide (x ≥ 2 ∧ ts[x]? = some result ∧ ts[y]? = some .num ∧ ts[z]? = some .num)

def Op.words : Op → List Nat
  | .base op => op.words
  | .extra op x y z => [op.tag,x,y,z,0]

structure Block where
  ops : List Op
  exit : Exit
deriving DecidableEq, Repr

structure Program where
  slots : List Ty
  blocks : List Block
deriving DecidableEq, Repr

def Program.wf (p : Program) : Bool :=
  decide (p.slots.take 2 = [.num,.num] ∧ p.slots.length ≤ 256 ∧
    0 < p.blocks.length ∧ p.blocks.length ≤ 64) &&
    p.blocks.all fun b => decide (b.ops.length < 1024) &&
      b.ops.all (Op.check p.slots) && b.exit.ok p.slots p.blocks.length

def Program.words (p : Program) : List Nat :=
  [0x45585001,p.slots.length] ++ p.slots.map (fun t =>
    match t with | .num => 0 | .flag => 1 | .unit => 2) ++
    [p.blocks.length] ++ p.blocks.flatMap fun b =>
      (b.ops.length+1) :: (b.ops.flatMap Op.words ++ b.exit.words)

def charge := Op.base .pay

def Block.meter (b : Block) :=
  match b.exit with
  | .loop .. => {b with ops := b.ops ++ [charge]}
  | _ => b

def Program.meter (p : Program) := {p with blocks := p.blocks.map Block.meter}

def matchesStages (p : Program) (a : Sections) : Bool :=
  p.wf && decide (a.a0 = p.words ∧ a.a1 = a.a0 ∧ a.a2 = p.meter.words)

def extraValue (op : Extra) (r : Regs) (a b : Nat) := do
  Extra.eval (← r a) (← r b) op

def exec (s : State) : Op → State
  | .base op => BufferCore.exec s op
  | .extra op x y z =>
    match s.phase with
    | .live _ =>
      match extraValue op s.regs y z with
      | some v => assign s x v
      | none => invalid s
    | _ => s

def unitStep (s : State) (implicitPay : Bool) (b : Block) : State :=
  let t := b.ops.foldl exec s
  match implicitPay,b.exit with
  | true,.loop .. => finish (exec t charge) b.exit
  | _,_ => finish t b.exit

def tick (p : Program) (implicitPay : Bool) (s : State) :=
  match s.phase with
  | .live k =>
    match p.blocks[k]? with
    | some b => unitStep s implicitPay b
    | none => invalid s
  | _ => s

def runAt (p : Program) (m : Bool) : Nat → State → State
  | 0,s => s
  | n+1,s => runAt p m n (tick p m s)

def atOp (p : Program) (s : State) (i : Nat) :=
  match s.phase with
  | .live k =>
    match p.blocks[k]? with
    | some b => (b.ops.take i).foldl exec s
    | none => invalid s
  | _ => s

def point (p : Program) (s : State) (n i : Nat) :=
  atOp p.meter (runAt p.meter false n s) i

theorem meter_step (p : Program) (s : State) : tick p.meter false s = tick p true s := by
  unfold tick
  cases s.phase <;> try rfl
  rename_i k
  simp only [Program.meter,List.getElem?_map]
  cases p.blocks[k]? with
  | none => rfl
  | some b => rcases b with ⟨ops,e⟩; cases e <;> simp [unitStep,Block.meter,List.foldl_append]

theorem meter_run (p : Program) (s : State) (n : Nat) :
    runAt p.meter false n s = runAt p true n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [runAt,runAt,meter_step,ih]

theorem run_more (p : Program) (m : Bool) (n k : Nat) (s : State) :
    runAt p m (n+k) s = runAt p m k (runAt p m n s) := by
  induction n generalizing s with
  | zero => simp [runAt]
  | succ n ih => rw [Nat.succ_add,runAt,runAt,ih]

end Air

end Expressions
