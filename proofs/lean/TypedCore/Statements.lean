import TypedCore.Syntax
import Functional.Wasm.Schedule

namespace TypedCore.Loop
open Functional Pilot Wasm.Schedule

structure Locals where
  index : Option Word := none
  byte : Option Word := none
deriving DecidableEq, Repr

def Expr.eval (xs : Array UInt8) (v : Locals) : Expr → Option Word
  | .ptr => some (word base)
  | .len => some (word xs.size)
  | .index => v.index
  | .byte => v.byte
  | .lit w => some w
  | .plus l r => do return (← l.eval xs v) + (← r.eval xs v)
  | .times l r => do return (← l.eval xs v) * (← r.eval xs v)

/-- Source reads use the entire address. The proof below must establish
    that the target's narrowing to i32 cannot change any admitted read. -/
def Operand.eval (xs : Array UInt8) (v : Locals) (tr : List Event) :
    Operand → Option (Word × List Event)
  | .pure e => do return (← e.eval xs v,tr)
  | .load e => do
    let address := (← e.eval xs v).toNat
    let byte ← (⟨xs⟩ : Store).read address
    return (word byte.toNat,.read address byte :: tr)

-- Each block exit restores the previous byte binding. Index updates
-- survive both branch and loop exits. A return discards all continuations.
abbrev Frames := List (Block × Option Word)

inductive Control where
  | live (code : Block) (stack : Frames)
  | done (value : Word)
  | exhausted
  | fault
deriving DecidableEq, Repr

structure Machine where
  control : Control
  locals : Locals
  fuel : Nat
  trace : List Event
deriving DecidableEq, Repr

def initialState (body : Block) (budget : Nat) : Machine :=
  ⟨.live body [], {}, budget, []⟩

def statement (xs : Array UInt8) (v : Locals) (f : Nat) (tr : List Event)
    (stack : Frames) : Block → Machine
  | .stop =>
    match stack with
    | [] => ⟨.fault,v,f,tr⟩
    | (k,old)::tail => ⟨.live k tail,{v with byte := old},f,tr⟩
  | .bindIndex e k =>
    match stack, v.index, e.eval xs v with
    | [], none, some i => ⟨.live k [],{v with index := some i},f,tr⟩
    | _, _, _ => ⟨.fault,v,f,tr⟩
  | .bindByte rhs k =>
    match rhs.eval xs v tr with
    | none => ⟨.fault,v,f,tr⟩
    | some (b,events) => ⟨.live k stack,{v with byte := some b},f,events⟩
  | .assign e k =>
    match v.index, e.eval xs v with
    | some _, some i => ⟨.live k stack,{v with index := some i},f,tr⟩
    | _, _ => ⟨.fault,v,f,tr⟩
  | .branch l r yes no k =>
    match l.eval xs v tr with
    | none => ⟨.fault,v,f,tr⟩
    | some (a,events) =>
      match r.eval xs v with
      | none => ⟨.fault,v,f,events⟩
      | some b =>
        ⟨.live (if a = b then yes else no) ((k,v.byte)::stack),v,f,events⟩
  | .loop l r body k =>
    match l.eval xs v, r.eval xs v with
    | some a, some b =>
      let test := a.slt b
      match f with
      | 0 => ⟨.exhausted,v,0,tr⟩
      | fuel+1 =>
        let next := if test then Control.live body ((.loop l r body k,v.byte)::stack)
          else Control.live k stack
        ⟨next,v,fuel,.debit :: tr⟩
    | _, _ => ⟨.fault,v,f,tr⟩
  | .ret e =>
    match e.eval xs v with
    | none => ⟨.fault,v,f,tr⟩
    | some w => ⟨.done w,v,f,.returned w :: tr⟩

def tick (xs : Array UInt8) (s : Machine) : Machine :=
  match s.control with
  | .live code stack => statement xs s.locals s.fuel s.trace stack code
  | _ => s

def walk (xs : Array UInt8) : Nat → Machine → Machine
  | 0, s => s
  | n+1, s => walk xs n (tick xs s)

def execute (body : Block) (xs : Array UInt8) (budget clock : Nat) :=
  walk xs clock (initialState body budget)

def notice (s : Machine) : Notice :=
  ⟨s.trace,s.fuel, match s.control with | .exhausted => true | _ => false⟩

theorem compose (xs : Array UInt8) (s : Machine) (n k : Nat) :
    walk xs (n+k) s = walk xs k (walk xs n s) := by
  induction n generalizing s with
  | zero => simp [walk]
  | succ n ih => rw [Nat.succ_add,walk,walk,ih]

theorem stable (xs : Array UInt8) {s : Machine} (h : tick xs s = s) (n : Nat) :
    walk xs n s = s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [walk,h,ih]

theorem operand_event {xs : Array UInt8} {v : Locals} {tr events : List Event}
    {o : Operand} {w : Word} (h : o.eval xs v tr = some (w,events)) :
    events = tr ∨ ∃ addr b, (⟨xs⟩ : Store).read addr = some b ∧ events = .read addr b :: tr := by
  cases o with
  | pure e =>
    cases he : e.eval xs v <;> simp [Operand.eval,he] at h
    exact .inl h.2.symm
  | load e =>
    cases he : e.eval xs v with
    | none => simp [Operand.eval,he] at h
    | some a =>
      cases hb : (⟨xs⟩ : Store).read a.toNat with
      | none => simp [Operand.eval,he,hb] at h
      | some b =>
        simp [Operand.eval,he,hb] at h
        exact .inr ⟨_,_,hb,h.2.symm⟩

theorem operand_move {xs : Array UInt8} {v : Locals} {tr events : List Event}
    {o : Operand} {w : Word} (h : o.eval xs v tr = some (w,events)) (f : Nat) :
    Moves ⟨tr,f,false⟩ ⟨events,f,false⟩ := by
  rcases operand_event h with rfl | ⟨_,_,_,rfl⟩
  · exact .inl rfl
  · exact .inr rfl

theorem statement_move (xs : Array UInt8) (v : Locals) (f : Nat) (tr : List Event)
    (stack : Frames) (code : Block) :
    Moves ⟨tr,f,false⟩ (notice (statement xs v f tr stack code)) := by
  cases code <;> simp only [statement]
  all_goals repeat' split
  all_goals first | exact .inl rfl | exact .inr rfl | exact operand_move (by assumption) f

theorem history (body : Block) (xs : Array UInt8) (b : Nat) :
    Steps (fun n => notice (execute body xs b n)) b := by
  refine ⟨rfl,fun n => ?_⟩
  simp only [execute,compose]
  generalize walk xs n (initialState body b) = s
  rcases s with ⟨c,v,f,tr⟩
  cases c with
  | live code stack => exact statement_move xs v f tr stack code
  | _ => exact .inl rfl

end TypedCore.Loop
