import HostSources.Observation
import FileWrite.Image

namespace HostSources
open Functional.Wasm (Kind wasmSection vec name sized kindByte instruction profile)
open Functional.Wasm.Kind
open FileWrite (field Image)

inductive Tool where
  | clock | draw | next
  deriving Repr, DecidableEq

inductive Op where
  | get (n : Nat) | set (n : Nat)
  | i (n : Nat) | w (n : Nat)
  | add | mul | mask | shr | wrap | extend | store
  | ffi | alloc
  deriving Repr, DecidableEq

def Op.bytes : Op → Bytes
  | .get n => instruction (.get n)
  | .set n => instruction (.set n)
  | .i n => instruction (.const32 n)
  | .w n => instruction (.const64 n)
  | .add => instruction .add
  | .mul => instruction .mul
  | .wrap => instruction .wrap
  | .extend => instruction .extend
  | .mask => [0x83]
  | .shr => [0x87]
  | .store => [0x3c,0,0]
  | .ffi => instruction (.call 2)
  | .alloc => instruction (.call 1)

def storeByte (k : Nat) : List Op :=
  let atPos := if k = 0 then 6 else 4 + 7*k
  let shift := atPos+3
  let mask := if k = 0 then shift else shift+2
  [.w k,.set (atPos+1),.get 3,.get (atPos+1),.add,.set atPos] ++
    (if k = 0 then [] else
      [.w (k*8),.set (shift+1),.get 2,.get (shift+1),.shr,.set shift]) ++
    [.w 255,.set mask,.get (if k = 0 then 2 else shift),.get mask,.mask,.set (atPos+2),
     .get atPos,.wrap,.get (atPos+2),.store]

def readStamp : List Op := [.ffi,.set 2,.w 8,.set 4,.get 4,.wrap,.alloc,.extend,.set 3]
def packStamp : List Op :=
  [.w 4294967296,.set 61,.get 3,.get 61,.mul,.set 60,.w 8,.set 62,
   .get 60,.get 62,.add,.set 59,.get 59]

def code : Tool → List Op
  | .clock => readStamp ++ (List.range 8).flatMap storeByte ++ packStamp
  | .draw => [.get 1,.ffi,.set 2,.get 2]
  | .next => [.i 1,.set 3,.get 3,.ffi,.set 2,.get 1,.ffi,.set 4,.get 4]

def locals : Tool → List Kind
  | .clock => (List.range 61).map fun k => if k ∈ [3,8,15,22,29,36,43,50] then i32 else i64
  | .draw => [i64]
  | .next => [i64,i32,i64]

def outer (t : Tool) : Bytes :=
  let fn := vec (locals t) (fun ty => [1,kindByte ty]) ++ (code t).flatMap Op.bytes ++
    instruction .ret ++ [11]
  let tag := if t = .clock then "time_now" else "random_bytes"
  let entry := if t = .clock then [i64,i64] else [i32,i32]
  let args := if t = .clock then [] else [i32]
  let types := [([i32],[]),([i32],[i32]),(args,[i64]),(entry,[i64])]
  let imports := [("sigil","fuel_decrement",0), ("sigil","alloc",1), ("ffi",tag,2)]
  ([0,97,115,109,1,0,0,0] : Bytes) ++
    wasmSection 1 (vec types (fun (a,b) =>
      [0x60] ++ sized (a.map kindByte) ++ sized (b.map kindByte))) ++
    wasmSection 2 (vec imports (fun (m,f,n) => name m ++ name f ++ [0] ++ Functional.Wasm.u n)) ++
    wasmSection 3 [1,3] ++ wasmSection 4 [1,112,1,1,1] ++ wasmSection 5 [1,0,1] ++
    wasmSection 6 [1,127,1,65,128,8,11] ++
    wasmSection 7 ([3] ++ name "memory" ++ [2,0] ++ name "BUMP_PTR" ++ [3,0] ++
      name "tool__tool_main" ++ [0,3]) ++
    wasmSection 9 [1,2,0,65,0,11,0,1,3] ++ wasmSection 10 (1 :: sized fn) ++ profile

def domains : List (String × UInt8) :=
  [("clock-grants",0),("entropy",0),("guest",3),("instrumentation",2),
   ("random-grants",0),("seed-state",0),("wall",0)]

def opDecl (tag : String) (n : Nat) (uses : List (String × UInt8)) : Bytes :=
  field "ffi" ++ field tag ++ [1,n.toUInt8,0,0,0] ++
  (List.replicate n ([0,1] : Bytes)).flatten ++ [1,0,0,0,1,1,uses.length.toUInt8,0,0,0] ++
  uses.flatMap (fun (s,m) => field s ++ [m])

def descriptor : Bytes :=
  "SIGIL-HOST-PROFILE".toUTF8.data.toList ++ [0,1,0,0,0] ++
  field "research-sources" ++ [1,0,0,0,0,0,0,0,7,0,0,0] ++
  domains.flatMap (fun (s,k) => field s ++ [k,0,1]) ++ [2,0,0,0] ++
  opDecl "random_bytes" 1 [("entropy",2),("guest",2),("instrumentation",1),
    ("random-grants",0),("seed-state",2)] ++
  opDecl "time_now" 0 [("clock-grants",0),("instrumentation",1),("wall",0)]

def template (t : Tool) : Image := ⟨CsvRead.inner,outer t,descriptor,"tool__tool_main"⟩

structure Bundle where
  time : Image
  single : Image
  double : Image
  deriving DecidableEq, Repr

def Bundle.atTool (b : Bundle) : Tool → Image
  | .clock => b.time
  | .draw => b.single
  | .next => b.double

def standard : Bundle := ⟨template .clock,template .draw,template .next⟩

def check (b : Bundle) := decide (b = standard)

end HostSources
