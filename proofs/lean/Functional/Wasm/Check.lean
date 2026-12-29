import Functional.Wasm.Decode

namespace Functional.Wasm

open Kind

def stackStep (locals : List Kind) (s : List Kind) : Inst → Option (List Kind)
  | .get x => do return (← locals[x]?) :: s
  | .set x => do
    let t :: tail := s | none
    guard (locals[x]? == some t)
    return tail
  | .const32 _ => some (i32 :: s)
  | .const64 _ => some (i64 :: s)
  | .add | .mul => match s with
    | i64 :: i64 :: t => some (i64 :: t)
    | _ => none
  | .ltS | .eq => match s with
    | i64 :: i64 :: t => some (i32 :: t)
    | _ => none
  | .eqz | .load8 => match s with
    | i32 :: _ => some s
    | _ => none
  | .wrap => match s with
    | i64 :: t => some (i32 :: t)
    | _ => none
  | .extend => match s with
    | i32 :: t => some (i64 :: t)
    | _ => none
  | .call 0 => match s with
    | i32 :: t => some t
    | _ => none
  | _ => none

/-- Only empty stacks at block boundaries, no dead instructions, no
    implicit function return and no branch to the function label. -/
def typed (locals : List Kind) : Nat → List Kind → Code → Bool
  | d, s, .stop => d > 0 && s.isEmpty
  | d, s, .block b k | d, s, .loop b k =>
    s.isEmpty && typed locals (d+1) [] b && typed locals d [] k
  | d, s, .cond t f k =>
    s == [i32] && typed locals (d+1) [] t && typed locals (d+1) [] f && typed locals d [] k
  | d, s, .op i k =>
    match i with
    | .ret => s == [i64] && k == .stop
    | .br x => x < d && s.isEmpty && k == .stop
    | .brIf x => x < d && s == [i32] && typed locals d [] k
    | other => match stackStep locals s other with
      | some t => typed locals d t k
      | none => false

def valid (b : Body) : Bool := typed (entryType.args ++ b.locals) 0 [] b.code

def seq (ops : List Inst) (k : Code := .stop) := ops.foldr Code.op k

def pack (hi lo out size : Nat) :=
  seq [.const64 4294967296, .set hi, .get 0, .get hi, .mul, .set lo,
       .get lo, .get size, .add, .set out, .get out, .ret]

def echoBody : Body := ⟨[i64,i64,i64], pack 4 3 2 1⟩

open Pilot

def exitCode : Layout → Code
  | .normal => pack 16 15 14 1
  | .early => pack 14 13 12 1

def foundCode : Layout → Code
  | .normal => seq [.const64 4294967296, .set 11, .get 0, .get 11, .mul, .set 10,
      .get 10, .get 2, .add, .set 9, .const64 1, .set 12,
      .get 9, .get 12, .add, .set 8, .get 8, .ret]
  | .early => pack 11 10 9 2

def missCode := seq [.const64 1, .set 13, .get 2, .get 13, .add, .set 2, .br 0]

def testCode : Layout → Code
  | .normal => seq [.const64 10, .set 7, .get 5, .get 7, .eq, .set 4, .get 4]
      (.cond (foundCode .normal) .stop missCode)
  | .early => seq [.const64 1, .set 6, .get 2, .get 6, .add, .set 2,
      .const64 10, .set 8, .get 4, .get 8, .eq, .set 7, .get 7]
      (.cond (foundCode .early) (.op (.br 1) .stop) .stop)

def loadCode (l : Layout) : Code :=
  let addr := if l = .normal then 6 else 5
  seq [.get 0, .get 2, .add, .set addr, .get addr, .wrap, .load8, .extend, .set (addr-1)]
    (testCode l)

def branchCode (l : Layout) := seq [.get 3, .eqz, .brIf 1] (loadCode l)

def loopCode (l : Layout) :=
  seq [.get 2, .get 1, .ltS, .set 3, .const32 1, .call 0] (branchCode l)

def lineBody (l : Layout) : Body :=
  let types := match l with
    | .normal => [i64,i32,i32] ++ List.replicate 12 i64
    | .early => [i64,i32,i64,i64,i64,i32] ++ List.replicate 7 i64
  ⟨types, seq [.const64 0, .set 2] (.block (.loop (loopCode l) .stop) (exitCode l))⟩

inductive Subject where
  | echo | line (layout : Layout)
deriving DecidableEq, Repr

def source : Subject → Program
  | .echo => Pilot.echo
  | .line l => lineCode l

def body : Subject → Body
  | .echo => echoBody
  | .line l => lineBody l

theorem well_typed (s : Subject) : valid (body s) = true := by
  cases s with
  | echo => rfl
  | line l => cases l <;> rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem parses (s : Subject) : readModule (binary (body s)) = some (body s) := by
  cases s with
  | echo => rfl
  | line l => cases l <;> rfl

end Functional.Wasm

namespace Functional.Wasm

/-- The caller fixes the proof subject ahead of validation. All six byte
    slices are taken from one fresh M1 observation (sections 6–8, 11–13). -/
def check (s : Subject) (a0 a1 a2 selection inner outer : ByteArray) : Bool :=
  decide (Lowering.validate a0 a1 a2 = some (source s)) &&
    selection.data.toList == entry && outer.size == 0 &&
    decide (parse inner.data.toList = some (body s)) && valid (body s)

theorem checked {s : Subject} {a0 a1 a2 selection inner outer : ByteArray}
    (h : check s a0 a1 a2 selection inner outer = true) :
    Lowering.validate a0 a1 a2 = some (source s) ∧
    selection.data.toList = entry ∧ outer.size = 0 ∧
    readModule inner.data.toList = some (body s) ∧
    binary (body s) = inner.data.toList ∧ valid (body s) = true := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, he⟩, ho⟩, hp⟩, hv⟩ := h
  exact ⟨ha, he, ho, (parse_exact hp).1, (parse_exact hp).2, hv⟩

theorem accepts (s : Subject) {a0 a1 a2 : ByteArray}
    (ha : Lowering.validate a0 a1 a2 = some (source s)) :
    check s a0 a1 a2 entry.toByteArray (binary (body s)).toByteArray ByteArray.empty = true := by
  simp [check, ha, parse, parses, guard, well_typed]

end Functional.Wasm
