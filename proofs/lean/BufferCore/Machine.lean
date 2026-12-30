import BufferCore.Code

namespace BufferCore

/-- The input occupies [base, floor). The rest of the live heap is
    [floor, top). Freshly reserved bytes cannot be read until written. -/
structure Heap where
  floor : Nat
  top : Nat
  cells : Nat → Option UInt8

def Heap.start (xs : Array UInt8) : Heap :=
  ⟨base+xs.size,base+xs.size,fun a => if a < base then none else xs[a-base]?⟩

def Heap.read (h : Heap) (a : Nat) : Option UInt8 :=
  if base ≤ a ∧ a < h.top then h.cells a else none

def Heap.write (h : Heap) (a : Nat) (v : UInt8) : Heap :=
  {h with cells := fun i => if i = a then some v else h.cells i}

def Heap.writable (h : Heap) (a : Nat) : Prop := h.floor ≤ a ∧ a < h.top

instance (h : Heap) (a : Nat) : Decidable (h.writable a) := by
  unfold Heap.writable
  infer_instance

/-- Conservative, single-page contract. No growth, signed-negative i32
    size, address truncation or bump overflow is justified here. -/
def Heap.reserve (h : Heap) (size : Nat) : Option Heap :=
  if size < 2^31 ∧ h.top + size ≤ 65536 then some {h with top := h.top + size} else none

inductive Event where
  | alloc (ptr size : Nat)
  | read (ptr : Nat) (v : UInt8)
  | write (ptr : Nat) (v : UInt8)
  | debit
  | refused
  | returned (v : Word)
deriving DecidableEq, Repr

structure World where
  heap : Heap
  fuel : Nat
  log : List Event

def World.start (xs : Array UInt8) (f : Nat) : World := ⟨.start xs,f,[]⟩

def World.load (w : World) (a : Nat) (v : UInt8) : World :=
  {w with log := .read a v :: w.log}

def World.store (w : World) (a : Nat) (v : UInt8) : World :=
  {w with heap := w.heap.write a v, log := .write a v :: w.log}

def World.grow (w : World) (n : Nat) (h : Heap) : World :=
  {w with heap := h, log := .alloc w.heap.top n :: w.log}

def World.pay (w : World) : World := ⟨w.heap,w.fuel-1,.debit :: w.log⟩
def World.refuse (w : World) : World := {w with log := .refused :: w.log}
def World.send (w : World) (v : Word) : World := {w with log := .returned v :: w.log}

abbrev Regs := Nat → Option Word

def put (r : Regs) (x : Nat) (v : Word) : Regs := fun y => if y = x then some v else r y

def args (xs : Array UInt8) : Regs := put (put (fun _ => none) 0 (word base)) 1 (word xs.size)

inductive Phase where
  | live (block : Nat)
  | done (value : Word)
  | refused
  | invalid
  | noSpace
deriving DecidableEq, Repr

structure State where
  phase : Phase
  regs : Regs
  world : World

def start (xs : Array UInt8) (fuel : Nat) : State := ⟨.live 0,args xs,.start xs fuel⟩

def Bin.eval (a b : Word) : Bin → Word
  | .add => a+b
  | .sub => a-b
  | .mul => a*b
  | .lt => if a.slt b then 1 else 0
  | .ge => if a.slt b then 0 else 1
  | .le => if b.slt a then 0 else 1

def invalid (s : State) : State := {s with phase := .invalid}

def assign (s : State) (x : Nat) (v : Word) : State := {s with regs := put s.regs x v}

def exec (s : State) (op : Op) : State :=
  match s.phase with
  | .live _ =>
    match op with
    | .lit x v => assign s x v
    | .copy x y => match s.regs y with
      | some v => assign s x v
      | none => invalid s
    | .bin op x y z => match s.regs y, s.regs z with
      | some a,some b => assign s x (op.eval a b)
      | _,_ => invalid s
    | .load x y => match s.regs y with
      | none => invalid s
      | some addr =>
        match s.world.heap.read addr.toNat with
        | none => invalid s
        | some v => {assign s x (word v.toNat) with world := s.world.load addr.toNat v}
    | .store x y => match s.regs x,s.regs y with
      | some addr,some data =>
        if s.world.heap.writable addr.toNat then
          {s with world := s.world.store addr.toNat (UInt8.ofNat data.toNat)}
        else invalid s
      | _,_ => invalid s
    | .alloc x y => match s.regs y with
      | none => invalid s
      | some size =>
        match s.world.heap.reserve size.toNat with
        | none => {s with phase := .noSpace}
        | some h => {assign s x (word s.world.heap.top) with world := s.world.grow size.toNat h}
    | .pay =>
      if s.world.fuel = 0 then {s with phase := .refused,world := s.world.refuse}
      else {s with world := s.world.pay}
  | _ => s

def finish (s : State) (e : Exit) : State :=
  match s.phase with
  | .live _ =>
    match e with
    | .ret x =>
      match s.regs x with
      | some v => {s with phase := .done v, world := s.world.send v}
      | none => invalid s
    | .jump k => {s with phase := .live k}
    | .loop c y z | .branch c y z _ =>
      match s.regs c with
      | some v => {s with phase := .live (if v = 0 then z else y)}
      | none => invalid s
  | _ => s

/-- One interpreter clock per basic block. In unmetered AIR the
    abstract debit occurs at the loop test. A2 executes explicit pay. -/
def block (abstractFuel : Bool) (s : State) (b : Block) : State :=
  let t := b.ops.foldl exec s
  match abstractFuel,b.exit with
  | true,.loop .. => finish (exec t .pay) b.exit
  | _,_ => finish t b.exit

def step (p : Program) (mode : Bool) (s : State) : State :=
  match s.phase with
  | .live k =>
    match p.blocks[k]? with
    | none => invalid s
    | some b => block mode s b
  | _ => s

def run (p : Program) (mode : Bool) : Nat → State → State
  | 0,s => s
  | n+1,s => run p mode n (step p mode s)

theorem step_agrees (p : Program) (s : State) : step p.meter false s = step p true s := by
  unfold step
  cases s.phase <;> try rfl
  rename_i k
  simp only [Program.meter,List.getElem?_map]
  cases p.blocks[k]? with
  | none => rfl
  | some b =>
    rcases b with ⟨ops,e⟩
    cases e <;> simp [block,Block.meter,List.foldl_append]

theorem meter_agrees (p : Program) (n : Nat) (s : State) :
    run p.meter false n s = run p true n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [run,run,step_agrees,ih]

theorem compose (p : Program) (m : Bool) (n k : Nat) (s : State) :
    run p m (n+k) s = run p m k (run p m n s) := by
  induction n generalizing s with
  | zero => simp [run]
  | succ n ih => rw [Nat.succ_add,run,run,ih]

theorem stable {p : Program} {m : Bool} {s : State} (h : step p m s = s) (n : Nat) :
    run p m n s = s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run,h,ih]

end BufferCore
