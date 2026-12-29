import CsvRead.Provider
import Functional.Wasm.Binary

/- Fixed control layout for the outer CSV guest. Straight-line segments
   are shared with the stack evaluator. The two readers differ in one
   i64.const operand. Neither grants access to an operation by its name. -/
namespace CsvRead
open Functional.Wasm (wasmSection vec name sized kindByte Kind instruction profile)

inductive Reader where
  | csv | comma
  deriving DecidableEq, Repr

def Reader.sep : Reader → UInt8
  | .csv => 10
  | .comma => 44

inductive Op where
  | get (x : Nat) | set (x : Nat)
  | num (x : Nat)
  | lt | eq | eqz | add | mul | sub | div | wrap | extend | load
  deriving DecidableEq, Repr

def Op.encode : Op → Bytes
  | .get i => instruction (.get i)
  | .set i => instruction (.set i)
  | .num v => instruction (.const64 v)
  | .lt => instruction .ltS
  | .eq => instruction .eq
  | .eqz => instruction .eqz
  | .add => instruction .add
  | .mul => instruction .mul
  | .wrap => instruction .wrap
  | .extend => instruction .extend
  | .load => instruction .load8
  | .sub => [0x7d]
  | .div => [0x7f]

abbrev Segment := List Op

def arguments : Segment := [.get 0,.get 1]
def isError : Segment := [.set 2,.num 0,.set 4,.get 2,.get 4,.lt,.set 3,.get 3]
def forward : Segment := [.get 2]
def unpack : Segment :=
  [.num word,.set 6,.get 2,.get 6,.div,.set 5,
   .num word,.set 9,.get 5,.get 9,.mul,.set 8,.get 2,.get 8,.sub,.set 7,
   .get 7,.set 10,.num 0,.set 11]
def checkIndex : Segment := [.get 11,.get 7,.lt,.set 12]
def exitTest : Segment := [.get 12,.eqz]
def loadNext : Segment :=
  [.get 5,.get 11,.add,.set 14,.get 14,.wrap,.load,.extend,.set 13,
   .get 10,.get 7,.eq,.set 15,.get 15]
def separator (d : Reader) : Segment :=
  [.num d.sep.toNat,.set 17,.get 13,.get 17,.eq,.set 16,.get 16]
def carriage : Segment := [.num 13,.set 19,.get 13,.get 19,.eq,.set 18,.get 18]
def mark : Segment := [.get 11,.set 10]
def advance : Segment := [.num 1,.set 20,.get 11,.get 20,.add,.set 11]
def pack : Segment :=
  [.num word,.set 23,.get 5,.get 23,.mul,.set 22,
   .get 22,.get 10,.add,.set 21,.get 21]

/-- A nested test, terminated by an empty-stack leaf. -/
inductive Tree where
  | leaf (ops : Segment)
  | test (ops : Segment) (yes no : Tree)

def update (d : Reader) : Tree :=
  .test loadNext (.test (separator d) (.leaf mark)
    (.test carriage (.leaf mark) (.leaf []))) (.leaf [])

def emit (ops : Segment) := ops.flatMap Op.encode
def Tree.encode : Tree → Bytes
  | .leaf ops => emit ops
  | .test ops a b => emit ops ++ [4,64] ++ a.encode ++ [5] ++ b.encode ++ [11]

def loopCode (d : Reader) : Bytes :=
  [2,64,3,64] ++ emit checkIndex ++ instruction (.const32 1) ++ instruction (.call 0) ++
  emit exitTest ++ instruction (.brIf 1) ++ (update d).encode ++ emit advance ++
  instruction (.br 0) ++ [11,11]

def body (d : Reader) : Bytes :=
  emit arguments ++ instruction (.call 2) ++ emit isError ++ [4,64] ++ emit forward ++
    instruction .ret ++ [5] ++ emit unpack ++ loopCode d ++ [11] ++ emit pack ++
    instruction .ret ++ [11]

open Functional.Wasm.Kind

def locals : List Kind :=
  [i64,i32,i64,i64,i64,i64,i64,i64,i64,i64,i32,i64,i64,i32,i32,i64,i32,i64,i64,i64,i64,i64]

def imports : List (String × String × Nat) :=
  [("sigil","fuel_decrement",0), ("sigil","alloc",1), ("ffi","fs_read",2)]

def types : List (List Kind × List Kind) :=
  [([i32],[]),([i32],[i32]),([i32,i32],[i64]),([i32,i32],[i64])]

def outer (d : Reader) : Bytes :=
  let fn := vec locals (fun t => [1, kindByte t]) ++ body d
  ([0,97,115,109,1,0,0,0] : Bytes) ++
    wasmSection 1 (vec types (fun (args,result) =>
      [0x60] ++ sized (args.map kindByte) ++ sized (result.map kindByte))) ++
    wasmSection 2 (vec imports (fun (m,f,n) => name m ++ name f ++ [0] ++ Functional.Wasm.u n)) ++
    wasmSection 3 [1,3] ++ wasmSection 4 [1,112,1,1,1] ++ wasmSection 5 [1,0,1] ++
    wasmSection 6 [1,127,1,65,128,8,11] ++
    wasmSection 7 ([3] ++ name "memory" ++ [2,0] ++ name "BUMP_PTR" ++ [3,0] ++
      name "tool__tool_main" ++ [0,3]) ++
    wasmSection 9 [1,2,0,65,0,11,0,1,3] ++ wasmSection 10 (1 :: sized fn) ++ profile

def inner : Bytes :=
  let sigs := Functional.Wasm.imports
  ([0,97,115,109,1,0,0,0] : Bytes) ++
    wasmSection 1 (vec sigs fun (_,t) =>
      [0x60] ++ sized (t.args.map kindByte) ++ sized (t.results.map kindByte)) ++
    wasmSection 2 (vec sigs.zipIdx fun ((field,_),i) =>
      name "sigil" ++ name field ++ [0] ++ Functional.Wasm.u i) ++
    wasmSection 3 [0] ++ wasmSection 5 [1,0,1] ++ wasmSection 6 [1,127,1,65,128,8,11] ++
    wasmSection 7 ([2] ++ name "memory" ++ [2,0] ++ name "BUMP_PTR" ++ [3,0]) ++ wasmSection 10 [0] ++ profile

structure Image where
  first : Bytes
  second : Bytes
  entry : String
  deriving DecidableEq, Repr

def image (d : Reader) : Image := ⟨inner,outer d,"tool__tool_main"⟩

def identify (raw : Image) : Option Reader :=
  if raw = image .csv then some .csv
  else if raw = image .comma then some .comma
  else none

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem delimiter_byte :
    (outer .csv)[334]? = some 10 ∧ (outer .comma)[334]? = some 44 ∧
    (outer .csv).set 334 44 = outer .comma := by decide +kernel

theorem distinct : image .csv ≠ image .comma := by
  intro h
  have e := congrArg (fun x : Image => x.second[334]?) h
  change (outer .csv)[334]? = (outer .comma)[334]? at e
  rw [delimiter_byte.1,delimiter_byte.2.1] at e
  contradiction

theorem identity {raw d} : identify raw = some d ↔ raw = image d := by
  unfold identify
  cases d <;> by_cases h : raw = image .csv <;>
    simp [h, distinct] <;> split <;> simp_all

end CsvRead
