import HttpHost.Service
import FileWrite.Image

namespace HttpHost
open KeyValue (Bytes)
open Functional.Wasm (wasmSection vec name sized kindByte instruction profile)
open Functional.Wasm.Kind
open FileWrite (field)

def Kind.importName : Kind → String
  | .get => "http_get"
  | .post => "http_post"
  | .hdrs => "http_post_hdrs"
  | .secret => "http_post_secret"

def Kind.arity : Kind → Nat
  | .get => 2
  | .post => 4
  | _ => 6

def Kind.locals : Kind → Nat
  | .get => 0
  | .post => 5
  | _ => 8

inductive Step where
  | two | url | header | op (i : FileWrite.Op)

def Step.encode : Step → Bytes
  | .two => instruction (.const32 2)
  | .url => instruction (.const32 22)
  | .header => instruction (.const32 24)
  | .op i => i.encode

def start : List Step :=
  [.url,.op (.set 3),.url,.op (.set 5),.op (.get 0),.op (.get 5),.op .add,.op (.set 4)]

def args : Kind → List Step
  | .get => [.op (.get 0),.op (.get 1)]
  | .hdrs | .secret => start ++
    [.two,.op (.set 6),.header,.op (.set 8),.op (.get 0),.op (.get 8),.op .add,.op (.set 7),
     .header,.op (.set 10),.op (.get 1),.op (.get 10),.op .sub,.op (.set 9),
     .op (.get 0),.op (.get 3),.op (.get 4),.op (.get 6),.op (.get 7),.op (.get 9)]
  | .post => start ++
    [.url,.op (.set 7),.op (.get 1),.op (.get 7),.op .sub,.op (.set 6),
     .op (.get 0),.op (.get 3),.op (.get 4),.op (.get 6)]

def outer (k : Kind) : Bytes :=
  let locals := i64 :: List.replicate k.locals i32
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

/-- Private conservative upper bound with Secret influences. The
    installed guest imports retain their existing Internal ABI. -/
def domains : List (String × UInt8 × UInt8 × UInt8) :=
  [("grant-copy",0,2,2),("guest",3,2,2),("net-grants",0,1,0),
   ("network",0,2,2),("secrets",0,2,0),("workers",0,2,2)]

def declaration (k : Kind) : Bytes :=
  field "ffi" ++ field k.importName ++ [1,k.arity.toUInt8,0,0,0] ++
    (List.replicate k.arity ([0,1] : Bytes)).flatten ++ [1,0,0,0,1,2] ++
    [6,0,0,0] ++ domains.flatMap (fun (d,_,_,a) => field d ++ [a])

def descriptor : Bytes :=
  "SIGIL-HOST-PROFILE".toUTF8.data.toList ++ [0,1,0,0,0] ++
    field "research-http" ++ [1,0,0,0,0,0,0,0,6,0,0,0] ++
    domains.flatMap (fun (d,k,l,_) => field d ++ [k,0,l]) ++
    [4,0,0,0] ++ [Kind.get,.post,.hdrs,.secret].flatMap declaration

abbrev Image := FileWrite.Image
def template (k : Kind) : Image := ⟨CsvRead.inner,outer k,descriptor,"tool__tool_main"⟩

structure Suite where
  get : Image
  post : Image
  hdrs : Image
  secret : Image
  deriving DecidableEq, Repr

def Suite.image (t : Suite) : Kind → Image
  | .get => t.get
  | .post => t.post
  | .hdrs => t.hdrs
  | .secret => t.secret

def standard : Suite := ⟨template .get,template .post,template .hdrs,template .secret⟩

def check (t : Suite) := decide (t = standard)

end HttpHost
