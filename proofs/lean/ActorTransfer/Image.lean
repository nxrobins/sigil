import ActorTransfer.Ledger

namespace ActorTransfer
open ActorCounter
open Functional.Wasm (Kind Signature imports vec name sized wasmSection kindByte u)

def workerId : Nat := 3540633210
def tickId : Nat := 519326623

/-- Straight-line operations plus the two trap idioms in Start. -/
inductive Instr where
  | get (i : Nat) | set (i : Nat)
  | lit (v : Nat) | word (v : Nat)
  | actorType | handler | rootId | store (offset : Nat)
  | negative | ne | trapIf (tmp : Nat)
  | debit | alloc | spawn | send | ask | split
  deriving Repr, DecidableEq

def encode : Instr → Bytes
  | .get i => 0x20 :: u i
  | .set i => 0x21 :: u i
  | .lit i => [0x41,i.toUInt8]
  | .word i => [0x42,i.toUInt8]
  | .actorType => [0x41,0xfa,0x8c,0xa7,0x98,0x7d]
  | .handler => [0x41,0x9f,0x97,0xd1,0xf7,0x01]
  | .rootId => [0x28,2,0]
  | .store n => [0x37,3,n.toUInt8]
  | .negative => [0x53,4,0x40,0,11]
  | .ne => [0x52]
  | .trapIf i => [4,0x40,0x41,1,0x21,i.toUInt8,0x20,i.toUInt8,4,0x40,0,11,0,5,11]
  | .debit => [16,0]
  | .send => [16,1]
  | .ask => [16,2]
  | .spawn => [16,3]
  | .alloc => [16,4]
  | .split => [16,6]

theorem immediates :
    workerId = 4294967296 - (128^5 - (122+12*128+39*128^2+24*128^3+125*128^4)) ∧
    tickId = 31+23*128+81*128^2+119*128^3+128^4 := by decide

def setup : List Instr :=
  [.get 0,.rootId,.set 1,.word 5,.set 3,.get 3,.word 0,.negative,
   .get 1,.get 3,.split,.set 2,.lit 1,.debit,.actorType,.lit 0,.alloc,
   .set 4,.get 4,.lit 0,.get 2,.lit 2,.spawn,.set 4]

def put (p x y : Nat) : List Instr :=
  [.lit 16,.alloc,.set p,.get p,.get x,.store 0,.get p,.get y,.store 8]

def prepare (p x y : Nat) : List Instr :=
  [.lit 1,.debit] ++ put p x y ++ put (p+1) x y ++ [.lit 16,.set (p+2)]

def callSite (p : Nat) : List Instr :=
  [.lit 1,.debit,.get 4,.handler,.get (p+1),.get (p+2)]

def posting : List Instr :=
  [.word 3,.set 5,.word 1,.set 6] ++ prepare 7 5 6 ++ callSite 7 ++ [.send]

def question (p x y ans expected : Nat) : List Instr :=
  prepare p x y ++ [.word 5,.set (p+3)] ++ callSite p ++
  [.get (p+3),.ask,.set ans,.word expected,.set (p+5),.get ans,.get (p+5),
   .ne,.set (p+4),.get (p+4),.trapIf (p+7)]

def first : List Instr := [.word 0,.set 11,.word 2,.set 12] ++ question 13 11 12 10 2
def second : List Instr := [.word 1,.set 22] ++ question 23 10 22 21 3 ++ [.get 21]
def startCode := setup ++ posting ++ first ++ second
def initCode : List Instr := [.word 0,.set 2,.get 0,.get 2,.store 0]

open Functional.Wasm.Kind in
def types : List Signature := imports.map Prod.snd ++
  [⟨[i32],[i64]⟩,⟨[i32,i32],[]⟩,⟨[i32,i64,i64],[i64]⟩]

def declarations : Bytes :=
  ([0,97,115,109,1,0,0,0] : Bytes) ++
  wasmSection 1 (vec types fun t =>
    [0x60] ++ sized (t.args.map kindByte) ++ sized (t.results.map kindByte)) ++
  wasmSection 2 (vec imports.zipIdx fun ((field,_),i) =>
    name "sigil" ++ name field ++ [0] ++ u i) ++
  wasmSection 3 [3,8,9,10] ++ wasmSection 4 [1,0x70,1,3,3] ++
  wasmSection 5 [1,0,1] ++ wasmSection 6 [1,0x7f,1,0x41,128,8,11] ++
  wasmSection 7 ([5] ++ name "memory" ++ [2,0] ++ name "BUMP_PTR" ++ [3,0] ++
    name "Main__Start" ++ [0,8] ++ name "Worker__init" ++ [0,9] ++
    name "Worker__Tick" ++ [0,10]) ++
  wasmSection 9 [1,2,0,0x41,0,11,0,3,8,9,10]

open Functional.Wasm.Kind in
def localTypes : List Kind :=
  [i32,i32,i64,i32,i64,i64,i32,i32,i32,i64,i64,i64,i32,i32,i32,i64,i32,i64,i32,i32,
   i64,i64,i32,i32,i32,i64,i32,i64,i32,i32]

def function (ks : List Kind) (code : List Instr) : Bytes :=
  sized (vec ks (fun k => [1,kindByte k]) ++ code.flatMap encode ++ [15,11])

def binary : Bytes := declarations ++ wasmSection 10
  ([3] ++ function localTypes startCode ++ function [.i64] initCode ++ sized ActorCounter.body)

end ActorTransfer
