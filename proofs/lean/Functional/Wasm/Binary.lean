import Functional.Lowering

/- A strict subgrammar of WebAssembly/spec 281d7a72. There is one
   interpretation of module declarations in this fragment. Indices and
   section lengths are unsigned. Const operands are signed LEB128, restricted
   here to nonnegative values. All controls have empty block signatures. -/
namespace Functional.Wasm

abbrev Bytes := List UInt8

inductive Kind where
  | i32 | i64
deriving Repr, DecidableEq

def kindByte : Kind → UInt8
  | .i32 => 0x7f
  | .i64 => 0x7e

structure Signature where
  args : List Kind
  results : List Kind

open Kind

def imports : List (String × Signature) :=
  [("fuel_decrement", ⟨[i32], []⟩),
   ("send", ⟨[i32,i32,i32,i32], []⟩),
   ("ask", ⟨[i32,i32,i32,i32,i64], [i64]⟩),
   ("spawn", ⟨[i32,i32,i32,i32,i32], [i32]⟩),
   ("alloc", ⟨[i32], [i32]⟩),
   ("cap_restrict", ⟨[i32,i32], [i32]⟩),
   ("cap_split", ⟨[i32,i64], [i32]⟩),
   ("cap_mint", ⟨[], [i32]⟩)]

def entryType : Signature := ⟨[i64,i64], [i64]⟩

/-- The largest accepted section is less than 256 bytes. No narrowing
    here is used on untrusted input to decide which body gets executed. -/
def u (n : Nat) : Bytes :=
  if n < 128 then [n.toUInt8] else [(128 + n % 128).toUInt8, (n / 128).toUInt8]

def sized (bs : Bytes) := u bs.length ++ bs
def wasmSection (id : UInt8) (bs : Bytes) := id :: sized bs
def vec (xs : List α) (f : α → Bytes) := u xs.length ++ xs.flatMap f
def name (s : String) := sized s.toUTF8.data.toList

def declarations : Bytes :=
  ([0,97,115,109,1,0,0,0] : Bytes) ++
  wasmSection 1 (vec (imports.map Prod.snd ++ [entryType]) fun t =>
    [0x60] ++ sized (t.args.map kindByte) ++ sized (t.results.map kindByte)) ++
  wasmSection 2 (vec imports.zipIdx fun ((field,_),i) =>
    name "sigil" ++ name field ++ [0] ++ u i) ++
  wasmSection 3 [1,8] ++                         -- one definition, type 8
  wasmSection 4 [1,0x70,1,1,1] ++               -- funcref table, min = max = 1
  wasmSection 5 [1,0,1] ++                      -- memory32, min = 1, no max
  wasmSection 6 [1,0x7f,1,0x41,128,8,11] ++     -- mutable i32, const 1024
  wasmSection 7 ([3] ++ name "memory" ++ [2,0] ++ name "BUMP_PTR" ++ [3,0] ++
    name "tool__tool_main" ++ [0,8]) ++
  wasmSection 9 [1,2,0,0x41,0,11,0,1,8]         -- active, table 0 at 0, func 8

def entry : Bytes := [0,8] ++ declarations

def profile : Bytes :=
  wasmSection 0 (name "sigil.host-profile" ++ [1,0,0,0] ++
    [0x9e,0x91,0xaf,0xc1,0xad,0xd6,0x9d,0x84,0xaf,0x57,0x71,0x10,0xcc,0xc0,0x2c,0x50,
     0xf6,0x61,0xe8,0x18,0x87,0xdf,0x97,0x7c,0x38,0x6c,0x95,0x97,0x61,0xb7,0x74,0x3b])

inductive Inst where
  | get (x : Nat) | set (x : Nat)
  | const32 (v : Nat) | const64 (v : Nat)
  | add | mul | ltS | eq | eqz | wrap | extend | load8
  | call (index : Nat)
  | br (depth : Nat) | brIf (depth : Nat) | ret
deriving DecidableEq, Repr

inductive Code where
  | stop
  | op (i : Inst) (next : Code)
  | block (body next : Code)
  | loop (body next : Code)
  | cond (yes no next : Code)
deriving DecidableEq, Repr

structure Body where
  locals : List Kind
  code : Code
deriving DecidableEq, Repr

/-- Nonnegative signed immediate in at most five bytes, sufficient for 2^32. -/
def signed : Nat → Nat → Bytes
  | 0, _ => []
  | k+1, n =>
    if n < 64 then [n.toUInt8] else (128 + n % 128).toUInt8 :: signed k (n / 128)

def instruction : Inst → Bytes
  | .get x => 0x20 :: u x
  | .set x => 0x21 :: u x
  | .const32 v => 0x41 :: signed 5 v
  | .const64 v => 0x42 :: signed 5 v
  | .add => [0x7c]
  | .mul => [0x7e]
  | .ltS => [0x53]
  | .eq => [0x51]
  | .eqz => [0x45]
  | .wrap => [0xa7]
  | .extend => [0xad]
  | .load8 => [0x2d,0,0]
  | .call x => 0x10 :: u x
  | .br d => 0x0c :: u d
  | .brIf d => 0x0d :: u d
  | .ret => [0x0f]

def instructions : Code → Bytes
  | .stop => []
  | .op i k => instruction i ++ instructions k
  | .block b k => [2,64] ++ instructions b ++ [11] ++ instructions k
  | .loop b k => [3,64] ++ instructions b ++ [11] ++ instructions k
  | .cond t f k => [4,64] ++ instructions t ++ [5] ++ instructions f ++ [11] ++ instructions k

def binary (b : Body) : Bytes :=
  let fn := vec b.locals (fun t => [1,kindByte t]) ++ instructions b.code ++ [11]
  declarations ++ wasmSection 10 (1 :: sized fn) ++ profile

end Functional.Wasm
