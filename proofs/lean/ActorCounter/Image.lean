import ActorCounter.Wire

namespace ActorCounter
open Functional.Wasm (Kind Signature imports vec name sized wasmSection kindByte u)

/-- Only straight-line instructions of the reviewed basic blocks. -/
inductive Op where
  | get (i : Nat) | set (i : Nat) | const32 | const64 (v : Nat)
  | load | store | ne | gtS | eqz | add | sub | debit
  deriving Repr, DecidableEq

def bytes : Op → Bytes
  | .get i => 0x20 :: u i
  | .set i => 0x21 :: u i
  | .const32 => [0x41,1]
  | .const64 n => [0x42, n.toUInt8]
  | .load => [0x29,3,0]
  | .store => [0x37,3,0]
  | .ne => [0x52]
  | .gtS => [0x55]
  | .eqz => [0x45]
  | .add => [0x7c]
  | .sub => [0x7d]
  | .debit => [0x10,0]

def compareCode : List Op := [.get 0,.load,.set 4,.get 4,.get 1,.ne,.set 3,.get 3]
def failCode : List Op := [.const32,.set 6,.get 6]
def enterCode : List Op := [.get 2,.set 7]
def guardCode : List Op :=
  [.const64 0,.set 9,.get 7,.get 9,.gtS,.set 8,.const32,.debit,.get 8,.eqz]
def updateCode : List Op :=
  [.get 0,.load,.set 11,.const64 1,.set 12,.get 11,.get 12,.add,.set 10,
   .get 0,.get 10,.store,.const64 1,.set 13,.get 7,.get 13,.sub,.set 7]
def returnCode : List Op := [.get 0,.load,.set 14,.get 14]

open Functional.Wasm.Kind in
def types : List Signature := imports.map Prod.snd ++ [⟨[i32,i64,i64],[i64]⟩]

def tick := "Main__Tick"

def declarations : Bytes :=
  ([0,97,115,109,1,0,0,0] : Bytes) ++
  wasmSection 1 (vec types fun t =>
    [0x60] ++ sized (t.args.map kindByte) ++ sized (t.results.map kindByte)) ++
  wasmSection 2 (vec imports.zipIdx fun ((field,_),i) =>
    name "sigil" ++ name field ++ [0] ++ u i) ++
  wasmSection 3 [1,8] ++ wasmSection 4 [1,0x70,1,1,1] ++
  wasmSection 5 [1,0,1] ++ wasmSection 6 [1,0x7f,1,0x41,128,8,11] ++
  wasmSection 7 ([3] ++ name "memory" ++ [2,0] ++ name "BUMP_PTR" ++ [3,0] ++
    name tick ++ [0,8]) ++
  wasmSection 9 [1,2,0,0x41,0,11,0,1,8]

open Functional.Wasm.Kind in
def locals : List Kind := [i32,i64,i32,i32,i64,i32,i64,i64,i64,i64,i64,i64]

/-- Fixed structured control. The trap arm has a second unreachable
    instruction after the nested test. Exit branches out of both blocks. -/
def body : Bytes :=
  vec locals (fun k => [1,kindByte k]) ++
  compareCode.flatMap bytes ++ [0x04,0x40] ++
  failCode.flatMap bytes ++ [0x04,0x40,0x00,0x0b,0x00,0x05,0x0b] ++
  enterCode.flatMap bytes ++ [0x02,0x40,0x03,0x40] ++
  guardCode.flatMap bytes ++ [0x0d,1] ++
  updateCode.flatMap bytes ++ [0x0c,0,0x0b,0x0b] ++
  returnCode.flatMap bytes ++ [0x0f,0x0b]

def binary := declarations ++ wasmSection 10 (1 :: sized body)

inductive Mode where
  | actor | tool
  deriving Repr, DecidableEq

/-- The adapter must compare the whole RuntimeModuleSpec before projecting
    this record. There is no caller-selected export or fallback here. -/
structure Subject where
  mode : Mode
  image : Bytes
  outer : Option Bytes
  moduleName : String
  entryName : String
  actorType : Nat
  exportName : String
  handler : Nat
  size : Nat
  budget : Nat
  deriving DecidableEq, Repr

def reviewed : Subject :=
  ⟨.actor,binary,none,"sigil","Main",2876357,tick,635662282,8,136⟩

def accepts (s : Subject) := decide (s = reviewed)

theorem fixed {s} : accepts s = true ↔ s = reviewed := by simp [accepts]

theorem entry_only {s} (ok : accepts s = true) :
    s.mode = .actor ∧ s.outer = none ∧ s.image = binary ∧
    s.exportName = "Main__Tick" ∧ s.handler = 635662282 ∧ s.budget = 136 := by
  rw [fixed.mp ok]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem imports_used :
    ((compareCode ++ failCode ++ enterCode ++ guardCode ++ updateCode ++ returnCode).filter
      (fun op => decide (op = .debit))) = [.debit] ∧
      (imports[0]?).map Prod.fst = some "fuel_decrement" := by decide +kernel

end ActorCounter
