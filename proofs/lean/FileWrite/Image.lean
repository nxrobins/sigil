import CsvRead.Program
import FileWrite.Result
import FileWrite.Realize

namespace FileWrite
open Functional.Wasm (wasmSection vec name sized kindByte Kind instruction profile)
open Functional.Wasm.Kind

inductive Op where
  | get (i : Nat) | set (i : Nat) | eight | add | sub

def Op.encode : Op → Bytes
  | .get n => instruction (.get n)
  | .set n => instruction (.set n)
  | .eight => instruction (.const32 8)
  | .add => [0x6a]
  | .sub => [0x6b]

def args : List Op :=
  [.eight,.set 3,.eight,.set 5,.get 0,.get 5,.add,.set 4,
   .eight,.set 7,.get 1,.get 7,.sub,.set 6,.get 0,.get 3,.get 4,.get 6]

def forward : List Op := [.set 2,.get 2]

def outer : Bytes :=
  let locals := [i64,i32,i32,i32,i32,i32]
  let fn := vec locals (fun t => [1, kindByte t]) ++ args.flatMap Op.encode ++
    instruction (.call 2) ++ forward.flatMap Op.encode ++ instruction .ret ++ [11]
  let types := [([i32],[]),([i32],[i32]),([i32,i32,i32,i32],[i64]),([i32,i32],[i64])]
  let imports := [("sigil","fuel_decrement",0), ("sigil","alloc",1), ("ffi","fs_write",2)]
  ([0,97,115,109,1,0,0,0] : Bytes) ++
    wasmSection 1 (vec types (fun (a,b) =>
      [0x60] ++ sized (a.map kindByte) ++ sized (b.map kindByte))) ++
    wasmSection 2 (vec imports (fun (m,f,n) => name m ++ name f ++ [0] ++ Functional.Wasm.u n)) ++
    wasmSection 3 [1,3] ++ wasmSection 4 [1,112,1,1,1] ++ wasmSection 5 [1,0,1] ++
    wasmSection 6 [1,127,1,65,128,8,11] ++
    wasmSection 7 ([3] ++ name "memory" ++ [2,0] ++ name "BUMP_PTR" ++ [3,0] ++
      name "tool__tool_main" ++ [0,3]) ++
    wasmSection 9 [1,2,0,65,0,11,0,1,3] ++ wasmSection 10 (1 :: sized fn) ++ profile

/-- A second, descriptive host declaration. This small encoder is restricted
    to the fixed counts and ASCII names of the six reviewed shared domains. -/
def field (s : String) : Bytes :=
  let bs := s.toUTF8.data.toList
  [bs.length.toUInt8,0,0,0] ++ bs

def domains : List (String × UInt8 × UInt8) :=
  [("file-bytes",0,1),("guest",3,0),("handle",0,2),("instrumentation",2,1),
   ("namespace",0,2),("write-grants",0,0)]

def descriptor : Bytes :=
  "SIGIL-HOST-PROFILE".toUTF8.data.toList ++ [0,1,0,0,0] ++
  field "research-unix-file-write" ++ [1,0,0,0,0,0,0,0,6,0,0,0] ++
  domains.flatMap (fun (d,k,_) => field d ++ [k,0,1]) ++
  [1,0,0,0] ++ field "ffi" ++ field "fs_write" ++
  [1,4,0,0,0,0,1,0,1,0,1,0,1,1,0,0,0,1,1,6,0,0,0] ++
  domains.flatMap (fun (d,_,m) => field d ++ [m])

structure Image where
  inner : Bytes
  executable : Bytes
  contract : Bytes
  entry : String
  deriving DecidableEq, Repr

def template : Image := ⟨CsvRead.inner,outer,descriptor,"tool__tool_main"⟩

inductive Val where
  | narrow (v : Int32)
  | wide (v : Int)

structure Frame where
  localAt : Nat → Val
  stack : List Val

def initialFrame (ptr len : Int32) : Frame :=
  ⟨fun i => if i = 0 then .narrow ptr else if i = 1 then .narrow len
    else if i = 2 then .wide 0 else .narrow 0, []⟩

def op (f : Frame) (i : Op) : Option Frame :=
  match i,f.stack with
  | .get n, s => some ⟨f.localAt,f.localAt n :: s⟩
  | .set n, v :: s => some ⟨fun j => if j = n then v else f.localAt j,s⟩
  | .eight, s => some ⟨f.localAt,.narrow 8 :: s⟩
  | .add, .narrow y :: .narrow x :: s => some ⟨f.localAt,.narrow (x+y) :: s⟩
  | .sub, .narrow y :: .narrow x :: s => some ⟨f.localAt,.narrow (x-y) :: s⟩
  | _,_ => none

def execute (f : Frame) : List Op → Option Frame
  | [] => some f
  | i :: is => (op f i).bind fun g => execute g is

def arguments (p n : Int32) : Option (Slice × Slice × Frame) := do
  let g ← execute (initialFrame p n) args
  let [.narrow len,.narrow body,.narrow size,.narrow path] := g.stack | none
  return (⟨path,size⟩,⟨body,len⟩,{g with stack := []})

def returned (g : Frame) (v : Int) : Option Int := do
  let h ← execute {g with stack := [.wide v]} forward
  let [.wide out] := h.stack | none
  return out

theorem stack (p n : Int32) :
    ∃ g, arguments p n = some (⟨p,8⟩,⟨p+8,n-8⟩,g) ∧ ∀ v, returned g v = some v := by
  refine ⟨_,rfl,fun _ => rfl⟩

end FileWrite
