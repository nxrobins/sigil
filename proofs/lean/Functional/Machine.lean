import Functional.Air

namespace Functional

/-- Only initialized, guest-readable bytes exist in this A0 store. The fresh
    host page surrounding them gives the guest no extra read authority. -/
structure Store where
  bytes : Array UInt8

def base : Nat := 1024

def Store.owns (m : Store) (address : Nat) : Prop :=
  base ≤ address ∧ address - base < m.bytes.size

def Store.read (m : Store) (address : Nat) : Option UInt8 :=
  if address < base then none else m.bytes[address - base]?

theorem read_initialized {m : Store} {a : Nat} (h : m.owns a) :
    m.read a = m.bytes[a - base]? ∧ ∃ v, m.read a = some v := by
  simp [Store.read, Nat.not_lt.mpr h.1, h.2]

theorem read_owned {m : Store} {a : Nat} {v : UInt8} (h : m.read a = some v) :
    m.owns a := by
  unfold Store.read at h
  split at h
  · contradiction
  · exact ⟨by omega, (Array.getElem?_eq_some_iff.mp h).choose⟩

inductive Event where
  | read (address : Nat) (value : UInt8)
  | debit
  | control (target : Nat)
  | returned (result : Word)
deriving Repr, DecidableEq

/-- A single control frame suffices because v1 admits no AIR calls.
    Locals are uninitialized until written. Parameters cannot be reassigned. -/
structure Frame where
  block : Nat
  pc : Nat
  locals : Array (Option Word)

structure State where
  frame : Frame
  memory : Store
  fuel : Nat
  trace : List Event  -- most recent first

inductive Fault where
  | badPC | uninitialized | invalidDestination | outsideInput | exhausted
  | divideZero | integerOverflow
deriving DecidableEq, Repr

inductive Transition where
  | next (state : State)
  | done (value : Word) (state : State)
  | failed (reason : Fault) (state : State)

def initial (p : Program) (input : Array UInt8) (fuel : Nat) : State :=
  let args := #[some (BitVec.ofNat 64 base), some (BitVec.ofNat 64 input.size)]
  ⟨⟨0,0, args ++ Array.replicate (p.types.length - 2) none⟩, ⟨input⟩,fuel,[]⟩

def State.validStart (s : State) (p : Program) (input : Array UInt8) (fuel : Nat) : Prop :=
  s.memory.bytes = input ∧ base + input.size ≤ 65536 ∧ s.frame.block = 0 ∧
  s.frame.pc = 0 ∧ s.fuel = fuel ∧ s.trace = [] ∧
  s.frame.locals.size = p.types.length ∧
  s.frame.locals[0]? = some (some (BitVec.ofNat 64 base)) ∧
  s.frame.locals[1]? = some (some (BitVec.ofNat 64 input.size)) ∧
  (∀ i, i < input.size → s.memory.owns (base + i))

theorem valid_launch {p : Program} {input : Array UInt8} (fuel : Nat)
    (hw : p.wf = true) (hn : input.size ≤ 4096) :
    (initial p input fuel).validStart p input fuel := by
  have ht := (entry_exists hw).1
  simp [State.validStart, initial, Store.owns, base, Array.getElem?_append]
  all_goals omega

theorem launch_exists {raw : ByteArray} {p : Program} {input : Array UInt8} (fuel : Nat)
    (hd : decode raw = some p) (hn : input.size ≤ 4096) :
    ∃ s : State, s.validStart p input fuel :=
  ⟨initial p input fuel, valid_launch fuel (decoder_sound hd).1 hn⟩

def State.get (s : State) (x : Nat) : Option Word := s.frame.locals[x]?.join

def State.put (s : State) (dst : Nat) (v : Word) : Transition :=
  if dst < 2 || dst ≥ s.frame.locals.size then .failed .invalidDestination s else
    let f := s.frame
    .next { s with frame := { f with pc := f.pc + 1, locals := f.locals.setIfInBounds dst (some v) } }

def State.transfer (s : State) (b : Nat) : Transition :=
  .next { s with frame := { s.frame with block := b, pc := 0 }, trace := .control b :: s.trace }

def flag (b : Bool) : Word := if b then 1 else 0

def State.binary (s : State) (x y z : Nat) (f : Word → Word → Word) : Transition :=
  match s.get y, s.get z with
  | some l, some r => s.put x (f l r)
  | _, _ => .failed .uninitialized s

def State.choose (s : State) (x yes no : Nat) : Transition :=
  match s.get x with
  | none => .failed .uninitialized s
  | some cond => s.transfer (if cond = 0 then no else yes)

def exec (s : State) : Op → Transition
  | .lit x v => s.put x v
  | .move x y => match s.get y with
    | some v => s.put x v
    | none => .failed .uninitialized s
  | .add x y z => s.binary x y z (· + ·)
  | .mul x y z => s.binary x y z (· * ·)
  | .sub x y z => s.binary x y z (· - ·)
  | .divS x y z =>
    match s.get y, s.get z with
    | some l, some r =>
      if r = 0 then .failed .divideZero s
      else if l = 0x8000000000000000 && r = 0xffffffffffffffff then .failed .integerOverflow s
      else s.put x (l.sdiv r)
    | _, _ => .failed .uninitialized s
  | .lt x y z => s.binary x y z (fun l r => flag (l.slt r))
  | .eq x y z => s.binary x y z (fun l r => flag (l == r))
  | .load8 x ptr => match s.get ptr with
    | none => .failed .uninitialized s
    | some w =>
      let a := w.toNat % 2^32
      match s.memory.read a with
      | none => .failed .outsideInput s
      | some b => ({ s with trace := .read a b :: s.trace } : State).put x (BitVec.ofNat 64 b.toNat)
  | .ret x => match s.get x with
    | none => .failed .uninitialized s
    | some v => .done v { s with trace := .returned v :: s.trace }
  | .jump b => s.transfer b
  | .loop x yes no => match s.fuel with
    | 0 => .failed .exhausted s
    | f+1 => ({ s with fuel := f, trace := .debit :: s.trace } : State).choose x yes no
  | .branch x yes no _ => s.choose x yes no

def fetch (p : Program) (f : Frame) : Option Op := do
  let b ← p.blocks[f.block]?
  b[f.pc]?

def step (p : Program) (s : State) : Transition :=
  match fetch p s.frame with
  | some op => exec s op
  | none => .failed .badPC s

inductive Step (p : Program) (s : State) : Transition → Prop where
  | fetched {op} (found : fetch p s.frame = some op) : Step p s (exec s op)
  | invalid (missing : fetch p s.frame = none) : Step p s (.failed .badPC s)

theorem step_iff {p : Program} {s : State} {t : Transition} :
    Step p s t ↔ step p s = t := by
  constructor
  · intro h
    cases h with
    | fetched h => simp [step,h]
    | invalid h => simp [step,h]
  · intro h
    subst t
    unfold step
    cases he : fetch p s.frame with
    | none => exact .invalid he
    | some op => exact .fetched he

theorem deterministic {p : Program} {s : State} {a b : Transition}
    (ha : Step p s a) (hb : Step p s b) : a = b :=
  (step_iff.mp ha).symm.trans (step_iff.mp hb)

theorem progress (p : Program) (s : State) : ∃ t, Step p s t :=
  ⟨step p s, step_iff.mpr rfl⟩

theorem loop_refuses_before_transfer (s : State) (x y z : Nat) (h : s.fuel = 0) :
    exec s (.loop x y z) = .failed .exhausted s := by simp [exec, h]

/-- Interpreter step limit is separate from cooperative fuel. A timeout
    leaves the last state available for continuation and proves no outcome. -/
def run (p : Program) : Nat → State → Transition
  | 0, s => .next s
  | n+1, s => match step p s with
    | .next s' => run p n s'
    | other => other

def output (s : State) (v : Word) : Option (Array UInt8) := do
  guard (v.toNat < 2^63)
  let len := v.toNat % 2^32
  if len = 0 then return #[]
  let address := v.toNat / 2^32
  guard (base ≤ address ∧ address-base+len ≤ s.memory.bytes.size)
  return s.memory.bytes.extract (address-base) (address-base+len)

end Functional

namespace Functional

def Transition.finalState : Transition → State
  | .next s | .done _ s | .failed _ s => s

/-- The pilot's state invariant covers frame width and the original
    memory. Traps and insufficient fuel preserve both as well. -/
def SameStore (s t : State) : Prop :=
  t.memory = s.memory ∧ t.frame.locals.size = s.frame.locals.size

theorem exec_preserves (s : State) (op : Op) :
    SameStore s (exec s op).finalState := by
  cases op <;> simp only [exec, State.binary, State.put, State.choose, State.transfer]
  all_goals
    repeat' first | split | simp only [SameStore, Transition.finalState,
      Array.size_setIfInBounds, and_self, eq_self]
  all_goals simp [SameStore, Transition.finalState]

theorem step_preserves {p : Program} {s : State} {t : Transition} (h : Step p s t) :
    SameStore s t.finalState := by
  cases h with
  | fetched => exact exec_preserves _ _
  | invalid => exact ⟨rfl, rfl⟩

theorem run_preserves (p : Program) (n : Nat) (s : State) :
    SameStore s (run p n s).finalState := by
  induction n generalizing s with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have h := step_preserves (p := p) (s := s) (step_iff.mpr rfl)
    rw [run]
    cases he : step p s <;> rw [he] at h
    · rename_i next
      exact ⟨(ih next).1.trans h.1, (ih next).2.trans h.2⟩
    · exact h
    · exact h

end Functional

namespace Functional

def recorded (m : Store) : List Event → Prop
  | [] => True
  | .read a v :: rest => m.read a = some v ∧ recorded m rest
  | _ :: rest => recorded m rest

def debits : List Event → Nat
  | [] => 0
  | .debit :: rest => debits rest + 1
  | _ :: rest => debits rest

def Accounted (input : Store) (budget : Nat) (s : State) : Prop :=
  s.memory = input ∧ recorded input s.trace ∧ s.fuel + debits s.trace = budget

theorem exec_accounted {s : State} {m : Store} {b : Nat}
    (h : Accounted m b s) (op : Op) : Accounted m b (exec s op).finalState := by
  obtain ⟨rfl, hr, hf⟩ := h
  cases op <;> simp only [exec, State.binary, State.put, State.choose, State.transfer]
  all_goals repeat' split
  all_goals simp_all [Accounted, Transition.finalState, debits, recorded] <;> omega

theorem all_prefixes_accounted (p : Program) (input : Array UInt8) (fuel bound : Nat) :
    Accounted ⟨input⟩ fuel (run p bound (initial p input fuel)).finalState := by
  suffices ∀ s, Accounted ⟨input⟩ fuel s → Accounted ⟨input⟩ fuel (run p bound s).finalState from
    this _ (by simp [initial, Accounted, recorded, debits])
  induction bound with
  | zero => exact fun _ h => h
  | succ n ih =>
    intro s h
    have hs : Accounted ⟨input⟩ fuel (step p s).finalState := by
      unfold step
      split
      · exact exec_accounted h _
      · exact h
    rw [run]
    cases he : step p s <;> rw [he] at hs
    · exact ih _ hs
    · exact hs
    · exact hs

end Functional
