import BufferWasm.Invocation
import ExpressionTyped.Evidence

/- These two single-function guests use the same declarations, profile,
   scalar immediates and addressing modes as the buffer guests. The extra
   opcodes and larger image limit are local to this research checker. -/
namespace ExpressionWasm
open Functional.Wasm (Bytes Kind Parse declarations profile vec kindByte sized
  wasmSection u signed frame unsigned positive localGroups)

inductive Num where
  | eq | gtS | and | or | shrS | divS | remS
deriving DecidableEq, Repr

inductive Ins where
  | basic (i : BufferWasm.Ins)
  | numeric (i : Num)
  | unreachable
deriving DecidableEq, Repr

inductive Code where
  | stop
  | op (i : Ins) (next : Code)
  | block (body next : Code)
  | loop (body next : Code)
  | cond (yes no next : Code)
deriving DecidableEq, Repr

structure Body where
  locals : List Kind
  code : Code
deriving DecidableEq, Repr

def Ins.bytes : Ins → Bytes
  | .basic i => i.bytes
  | .numeric .eq => [81]
  | .numeric .gtS => [85]
  | .numeric .and => [131]
  | .numeric .or => [132]
  | .numeric .shrS => [135]
  | .numeric .divS => [127]
  | .numeric .remS => [129]
  | .unreachable => [0]

def Code.bytes : Code → Bytes
  | .stop => []
  | .op i k => i.bytes ++ k.bytes
  | .block b k => [2,64] ++ b.bytes ++ [11] ++ k.bytes
  | .loop b k => [3,64] ++ b.bytes ++ [11] ++ k.bytes
  | .cond y n k => [4,64] ++ y.bytes ++ [5] ++ n.bytes ++ [11] ++ k.bytes

def binary (b : Body) : Bytes :=
  let fn := vec b.locals (fun t => [1,kindByte t]) ++ b.code.bytes ++ [11]
  declarations ++ wasmSection 10 (1 :: sized fn) ++ profile

def atom (b : UInt8) (xs : Bytes) : Option (Ins × Bytes) := do
  match b.toNat with
  | 0 => return (.unreachable,xs)
  | 81 => return (.numeric .eq,xs)
  | 85 => return (.numeric .gtS,xs)
  | 127 => return (.numeric .divS,xs)
  | 129 => return (.numeric .remS,xs)
  | 131 => return (.numeric .and,xs)
  | 132 => return (.numeric .or,xs)
  | 135 => return (.numeric .shrS,xs)
  | _ => return (← BufferWasm.atom b xs).map Ins.basic id

def expression : Nat → Parse Code
  | 0,_ | _,[] => none
  | k+1,b :: rest => do
    match b.toNat with
    | 5 | 11 => return (.stop,b::rest)
    | 2 | 3 =>
      let 64 :: inner := rest | none
      let (body,11::after) ← expression k inner | none
      let (next,tail) ← expression k after
      return (if b = 2 then .block body next else .loop body next,tail)
    | 4 =>
      let 64 :: inner := rest | none
      let (yes,5::mid) ← expression k inner | none
      let (no,11::after) ← expression k mid | none
      let (next,tail) ← expression k after
      return (.cond yes no next,tail)
    | _ =>
      let (i,after) ← atom b rest
      let (next,tail) ← expression k after
      return (.op i next,tail)

def readModule (raw : Bytes) : Option Body := do
  guard (raw.length ≤ 3072)
  guard (raw.take declarations.length == declarations)
  let 10 :: rest := raw.drop declarations.length | none
  let (1 :: code,custom) ← frame rest | none
  guard (custom == profile)
  let (fn,[]) ← frame code | none
  let (n,xs) ← unsigned fn
  guard (n ≤ 254)
  let (locals,body) ← localGroups n xs
  let (instrs,[11]) ← expression 1024 body | none
  return ⟨locals,instrs⟩

def parse (raw : Bytes) : Option Body := do
  let b ← readModule raw
  guard (binary b == raw)
  return b

theorem parse_exact {raw b} (h : parse raw = some b) :
    readModule raw = some b ∧ binary b = raw := by
  cases found : readModule raw with
  | none => simp [parse,found] at h
  | some c =>
    by_cases same : binary c = raw
    · simp [parse,found,same,guard] at h
      exact ⟨congrArg some h,h ▸ same⟩
    · simp [parse,found,guard,same] at h
      contradiction

end ExpressionWasm
