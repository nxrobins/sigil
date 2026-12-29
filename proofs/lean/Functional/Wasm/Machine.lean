import Functional.Wasm.Check

namespace Functional.Wasm

inductive Value where
  | i32 (v : BitVec 32)
  | i64 (v : Word)
deriving Repr, DecidableEq

def zero : Kind → Value
  | .i32 => .i32 0
  | .i64 => .i64 0

/-- An empty-signature label saves the normal continuation and the
    continuation on a branch to that label. The latter re-enters a loop. -/
structure Label where
  exit : Code
  target : Code

inductive Result where
  | returned (v : Word)
  | exhausted
  | trap
  | forbidden (index : Nat)
deriving Repr, DecidableEq

abbrev Stack := List Value

inductive Control where
  | live (code : Code) (labels : List Label) (locals stack : Stack)
  | halt (result : Result)

structure Config where
  pc : Control
  fuel : Nat
  trace : List Event

def start (b : Body) (xs : Array UInt8) (f : Nat) : Config :=
  let args := [Value.i64 (Pilot.word base), .i64 (Pilot.word xs.size)]
  ⟨.live b.code [] (args ++ b.locals.map zero) [], f, []⟩

/-- The actual memory is a fresh page, zero outside the input. Reading
    those zeros is defined here, and must be ruled out by the proof. -/
def page (xs : Array UInt8) (a : Nat) : Option UInt8 :=
  if a ≥ 65536 then none
  else if a < base then some 0 else some (xs[a-base]?.getD 0)

def jump (d : Nat) (labels : List Label) (ls : Stack) : Control :=
  match labels.drop d with
  | [] => .halt .trap
  | l :: rest => .live l.target rest ls []

def bit (x : Bool) : Value := .i32 (if x then 1 else 0)

/-- One modeled instruction, combining administrative reductions such as
    br_if + br and unwinding the label stack. No guest writes or indirect
    calls exist in the grammar. Record a distinct, irreversible outcome for
    any attempt to invoke a host function other than the one-unit debit. -/
def instructionStep (xs : Array UInt8) (i : Inst) (k : Code) (labels : List Label)
    (ls s : Stack) (f : Nat) (tr : List Event) : Config :=
  let next := fun stack => Config.mk (.live k labels ls stack) f tr
  let trap := Config.mk (.halt .trap) f tr
  match i, s with
  | .get x, t => match ls[x]? with
    | some v => next (v :: t)
    | none => trap
  | .set x, v :: t =>
    if x < ls.length then ⟨.live k labels (ls.set x v) t, f, tr⟩ else trap
  | .const32 n, t => next (.i32 (BitVec.ofNat 32 n) :: t)
  | .const64 n, t => next (.i64 (BitVec.ofNat 64 n) :: t)
  | .add, .i64 b :: .i64 a :: t => next (.i64 (a+b) :: t)
  | .mul, .i64 b :: .i64 a :: t => next (.i64 (a*b) :: t)
  | .ltS, .i64 b :: .i64 a :: t => next (bit (a.slt b) :: t)
  | .eq, .i64 b :: .i64 a :: t => next (bit (a == b) :: t)
  | .eqz, .i32 a :: t => next (bit (a == 0) :: t)
  | .wrap, .i64 a :: t => next (.i32 (a.truncate 32) :: t)
  | .extend, .i32 a :: t => next (.i64 (a.zeroExtend 64) :: t)
  | .load8, .i32 a :: t => match page xs a.toNat with
    | none => trap
    | some b => ⟨.live k labels ls (.i32 (BitVec.ofNat 32 b.toNat) :: t),
        f, .read a.toNat b :: tr⟩
  | .call 0, .i32 a :: t =>
    if a ≠ 1 then trap else
      match f with
      | 0 => ⟨.halt .exhausted, 0, tr⟩
      | n+1 => ⟨.live k labels ls t, n, .debit :: tr⟩
  | .call x, _ => ⟨.halt (.forbidden x), f, tr⟩
  | .br d, [] => ⟨jump d labels ls, f, tr⟩
  | .brIf d, [.i32 a] => if a = 0 then next [] else ⟨jump d labels ls, f, tr⟩
  | .ret, [.i64 a] => ⟨.halt (.returned a), f, .returned a :: tr⟩
  | _, _ => trap

def step (xs : Array UInt8) : Config → Config
  | ⟨.live c labels ls s, f, tr⟩ =>
    match c, labels, s with
    | .stop, l :: rest, [] => ⟨.live l.exit rest ls [], f, tr⟩
    | .block b k, _, [] => ⟨.live b (⟨k,k⟩ :: labels) ls [], f, tr⟩
    | .loop b k, _, [] => ⟨.live b (⟨k,c⟩ :: labels) ls [], f, tr⟩
    | .cond t e k, _, [.i32 a] =>
      ⟨.live (if a = 0 then e else t) (⟨k,k⟩ :: labels) ls [], f, tr⟩
    | .op i k, _, _ => instructionStep xs i k labels ls s f tr
    | _, _, _ => ⟨.halt .trap, f, tr⟩
  | t => t

def walk (xs : Array UInt8) : Nat → Config → Config
  | 0, t => t
  | n+1, t => walk xs n (step xs t)

theorem compose (xs : Array UInt8) (m n : Nat) (t : Config) :
    walk xs (m+n) t = walk xs n (walk xs m t) := by
  induction m generalizing t with
  | zero => simp [walk]
  | succ m ih => rw [Nat.succ_add, walk, walk, ih]

theorem halted (xs : Array UInt8) (r : Result) (f : Nat) (tr : List Event) (n : Nat) :
    walk xs n ⟨.halt r,f,tr⟩ = ⟨.halt r,f,tr⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem echo_walk (xs : Array UInt8) (budget extra : Nat) :
    walk xs (extra+12) (start echoBody xs budget) =
    ⟨.halt (.returned (Pilot.packed xs.size)),budget,[.returned (Pilot.packed xs.size)]⟩ := by
  rw [Nat.add_comm, compose]
  exact halted xs _ _ _ extra

end Functional.Wasm
