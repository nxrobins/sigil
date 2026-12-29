import Functional.Wasm.Decode
import CodecTyped.Evidence

namespace CodecWasm
open Functional.Wasm (Bytes Kind Parse Signature imports entryType name profile vec kindByte sized
  wasmSection u signed frame unsigned positive localGroups)

inductive Ins where
  | get (i : Nat) | set (i : Nat)
  | int (n : Nat) | long (n : Nat)
  | add | sub | mul | divS | ltS | geS | leS | gtS | eq | eqz | unreachable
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
  | .divS => [127]
  | .eq => [81]
  | .gtS => [85]
  | .unreachable => [0]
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

structure Image where
  auxiliary : Body
  main : Body
deriving DecidableEq, Repr

def helperType : Signature := ⟨[.i64],[.i64]⟩

-- The two definitions use type indices 8 and 9. Both have table slots.
-- Only function 9 is exported. The eight imports and profile are pinned.
def declarations : Bytes :=
  ([0,97,115,109,1,0,0,0] : Bytes) ++
  wasmSection 1 (vec (imports.map Prod.snd ++ [helperType,entryType]) fun t =>
    [0x60] ++ sized (t.args.map kindByte) ++ sized (t.results.map kindByte)) ++
  wasmSection 2 (vec imports.zipIdx fun ((field,_),i) =>
    name "sigil" ++ name field ++ [0] ++ u i) ++
  wasmSection 3 [2,8,9] ++
  wasmSection 4 [1,0x70,1,2,2] ++
  wasmSection 5 [1,0,1] ++
  wasmSection 6 [1,0x7f,1,0x41,128,8,11] ++
  wasmSection 7 ([3] ++ name "memory" ++ [2,0] ++ name "BUMP_PTR" ++ [3,0] ++
    name "tool__tool_main" ++ [0,9]) ++
  wasmSection 9 [1,2,0,0x41,0,11,0,2,8,9]

def fnBytes (b : Body) : Bytes :=
  vec b.locals (fun t => [1,kindByte t]) ++ b.code.bytes ++ [11]

def payload (m : Image) : Bytes :=
  2 :: (sized (fnBytes m.auxiliary) ++ sized (fnBytes m.main))

def binary (m : Image) : Bytes :=
  declarations ++ wasmSection 10 (payload m) ++ profile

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
  | 127 => return (.divS,xs)
  | 81 => return (.eq,xs)
  | 85 => return (.gtS,xs)
  | 0 => return (.unreachable,xs)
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

def readBody (fn : Bytes) : Option Body := do
  let (n,xs) ← unsigned fn
  guard (n ≤ 254)
  let (locals,body) ← localGroups n xs
  let (instrs,[11]) ← expression 640 body | none
  return ⟨locals,instrs⟩

def readModule (raw : Bytes) : Option Image := do
  guard (raw.length ≤ 2048)
  guard (raw.take declarations.length == declarations)
  let 10 :: rest := raw.drop declarations.length | none
  let (2 :: code,custom) ← frame rest | none
  guard (custom == profile)
  let (f,tail) ← frame code
  let (g,[]) ← frame tail | none
  return ⟨← readBody f,← readBody g⟩

def parse (raw : Bytes) : Option Image := do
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

end CodecWasm
