import KeyValue.Sequence
import FileWrite.Image

namespace KeyValue
open Functional.Wasm (wasmSection vec name sized kindByte instruction profile)
open Functional.Wasm.Kind
open FileWrite (field)

inductive Kind where
  | put | get | delete
  deriving DecidableEq, Repr

def Kind.importName : Kind → String
  | .put => "kv_put"
  | .get => "kv_get"
  | .delete => "kv_delete"

def Kind.arity : Kind → Nat
  | .put => 6
  | _ => 4

/-- Extra i32 constants are the only difference in the tiny stack
    interpreter's instruction set relative to the file writer. -/
inductive Step where
  | two | four | op (i : FileWrite.Op)

def Step.encode : Step → Bytes
  | .two => instruction (.const32 2)
  | .four => instruction (.const32 4)
  | .op i => i.encode

def start : List Step :=
  [.two,.op (.set 3),.two,.op (.set 5),.op (.get 0),.op (.get 5),.op .add,.op (.set 4)]

def args : Kind → List Step
  | .put => start ++
    [.two,.op (.set 6),.four,.op (.set 8),.op (.get 0),.op (.get 8),.op .add,.op (.set 7),
     .four,.op (.set 10),.op (.get 1),.op (.get 10),.op .sub,.op (.set 9),
     .op (.get 0),.op (.get 3),.op (.get 4),.op (.get 6),.op (.get 7),.op (.get 9)]
  | .get | .delete => start ++
    [.two,.op (.set 7),.op (.get 1),.op (.get 7),.op .sub,.op (.set 6),
     .op (.get 0),.op (.get 3),.op (.get 4),.op (.get 6)]

def outer (k : Kind) : Bytes :=
  let locals := i64 :: List.replicate (if k = .put then 8 else 5) i32
  let fn := vec locals (fun t => [1, kindByte t]) ++ (args k).flatMap Step.encode ++
    instruction (.call 2) ++ FileWrite.forward.flatMap FileWrite.Op.encode ++ instruction .ret ++ [11]
  let types := [([i32],[]),([i32],[i32]),(List.replicate k.arity i32,[i64]),([i32,i32],[i64])]
  let imports := [("sigil","fuel_decrement",0), ("sigil","alloc",1), ("ffi",k.importName,2)]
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
  [("guest",3),("instrumentation",2),("published",0),("read-grants",0),
   ("temporary",0),("write-grants",0)]

def access (k : Kind) : List (String × UInt8) :=
  ([("guest",if k = .get then 2 else 0),("instrumentation",1),
   ("published",if k = .get then 0 else 2)] : List (String × UInt8)) ++
  (match k with
  | .get => [("read-grants",0)]
  | .put => [("temporary",2),("write-grants",0)]
  | .delete => [("write-grants",0)] : List (String × UInt8))

def declaration (k : Kind) : Bytes :=
  field "ffi" ++ field k.importName ++ [1,k.arity.toUInt8,0,0,0] ++
    (List.replicate k.arity ([0,1] : Bytes)).flatten ++ [1,0,0,0,1,1] ++
    [(access k).length.toUInt8,0,0,0] ++ (access k).flatMap (fun (d,a) => field d ++ [a])

def descriptor : Bytes :=
  "SIGIL-HOST-PROFILE".toUTF8.data.toList ++ [0,1,0,0,0] ++
    field "research-kv" ++ [1,0,0,0,0,0,0,0,6,0,0,0] ++
    domains.flatMap (fun (d,k) => field d ++ [k,0,1]) ++
    [3,0,0,0] ++ [Kind.delete,.get,.put].flatMap declaration

abbrev Image := FileWrite.Image
def template (k : Kind) : Image := ⟨CsvRead.inner,outer k,descriptor,"tool__tool_main"⟩

structure Trio where
  writer : Image
  reader : Image
  remover : Image
  deriving DecidableEq, Repr

def Trio.image (t : Trio) : Kind → Image
  | .put => t.writer
  | .get => t.reader
  | .delete => t.remover

def standard : Trio := ⟨template .put,template .get,template .delete⟩

def check (t : Trio) := decide (t = standard)

end KeyValue
