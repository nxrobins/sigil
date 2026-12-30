import Functional.Wasm.Decode
import BufferCore.Code

/- A separate grammar for the allocating projections. The import table,
   sections outside the code, profile and integer readers are shared
   with the restricted read-only development. -/
namespace BufferWasm
open Functional.Wasm (Bytes Kind Parse declarations profile vec kindByte sized
  wasmSection u signed frame unsigned positive localGroups)

inductive Ins where
  | get (i : Nat) | set (i : Nat)
  | int (n : Nat) | long (n : Nat)
  | add | sub | mul | ltS | geS | leS | eqz
  | wrap | extend | load8 | store8
  | call (i : Nat)
  | br (d : Nat) | brIf (d : Nat) | ret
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
  | .get i => 32 :: u i
  | .set i => 33 :: u i
  | .int n => 65 :: signed 5 n
  | .long n => 66 :: signed 5 n
  | .add => [124]
  | .sub => [125]
  | .mul => [126]
  | .ltS => [83]
  | .geS => [89]
  | .leS => [87]
  | .eqz => [69]
  | .wrap => [167]
  | .extend => [173]
  | .load8 => [45,0,0]
  | .store8 => [60,0,0]
  | .call i => 16 :: u i
  | .br d => 12 :: u d
  | .brIf d => 13 :: u d
  | .ret => [15]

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
  | 32 => return (← unsigned xs).map Ins.get id
  | 33 => return (← unsigned xs).map Ins.set id
  | 65 =>
    let (n,rest) ← positive 5 xs
    guard (n < 2^31)
    return (.int n,rest)
  | 66 => return (← positive 5 xs).map Ins.long id
  | 124 => return (.add,xs)
  | 125 => return (.sub,xs)
  | 126 => return (.mul,xs)
  | 83 => return (.ltS,xs)
  | 89 => return (.geS,xs)
  | 87 => return (.leS,xs)
  | 69 => return (.eqz,xs)
  | 167 => return (.wrap,xs)
  | 173 => return (.extend,xs)
  | 45 | 60 =>
    let 0 :: 0 :: tail := xs | none
    return (if b = 45 then .load8 else .store8,tail)
  | 16 => return (← unsigned xs).map Ins.call id
  | 12 => return (← unsigned xs).map Ins.br id
  | 13 => return (← unsigned xs).map Ins.brIf id
  | 15 => return (.ret,xs)
  | _ => none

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
  guard (raw.length ≤ 2048)
  guard (raw.take declarations.length == declarations)
  let 10 :: rest := raw.drop declarations.length | none
  let (1 :: code,custom) ← frame rest | none
  guard (custom == profile)
  let (fn,[]) ← frame code | none
  let (n,xs) ← unsigned fn
  guard (n ≤ 254)
  let (locals,body) ← localGroups n xs
  let (instrs,[11]) ← expression 512 body | none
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

end BufferWasm
