import StreamLine.Bound
import Functional.Wasm.Output

namespace StreamLine
open Functional.Pilot

structure Image where
  layout : Layout
  a0 : ByteArray
  a1 : ByteArray
  a2 : ByteArray
  entry : ByteArray
  inner : ByteArray
  outer : ByteArray

def checked (i : Image) : Bool :=
  Functional.Wasm.check (.line i.layout) i.a0 i.a1 i.a2 i.entry i.inner i.outer

open Functional in
def reference (l : Layout) : Image :=
  let prog := lineCode l
  let raw := (encode prog).toByteArray
  ⟨l,raw,raw,(Lowering.imageBytes (Lowering.lower prog)).toByteArray,
    Wasm.entry.toByteArray,(Wasm.binary (Wasm.body (.line l))).toByteArray,ByteArray.empty⟩

theorem accepts (l : Layout) : checked (reference l) = true := by
  simp only [checked, reference]
  apply Functional.Wasm.accepts
  exact Functional.Lowering.validates_reference (line_decodes l)

inductive Engine where
  | air | wasm
deriving DecidableEq, Repr

open Functional in
/-- Each chunk gets fresh memory, length plus one guest units and a
    separate bound on interpreter steps. Extract both output and debit. -/
def evaluate (i : Image) (engine : Engine) (xs : Array UInt8) : Option (Bytes × Nat) := do
  let b := xs.size + 1
  match engine with
  | .air =>
    let prog ← decode i.a0
    let .done v s := Functional.run prog (Wasm.nAir xs) (Functional.initial prog xs b) | none
    return ((← output s v).toList,b - s.fuel)
  | .wasm =>
    let fn ← Wasm.readModule i.inner.data.toList
    let cfg := Wasm.walk xs (Wasm.nWasm xs) (Wasm.start fn xs b)
    let .halt (.returned v) := cfg.pc | none
    return ((← Wasm.unpackResult xs v).toList,b - cfg.fuel)

variable {i : Image}

open Functional in
theorem evaluate_air (h : checked i = true) (xs : Array UInt8) (small : xs.size ≤ 4096) :
    evaluate i .air xs = some ((firstLine xs).toList,cost xs) := by
  have link := (Wasm.checked h).1
  have dec : decode i.a0 = some (lineCode i.layout) := (Lowering.validated link).1
  have m := (line_correct i.layout xs small (xs.size+1) (Wasm.nAir xs) (Nat.le_refl _)).2
  have enough : cost xs ≤ xs.size+1 := Nat.succ_le_succ (firstLF_bound xs)
  rw [if_pos enough] at m
  obtain ⟨s,v,ok,_,out,_,spent,_⟩ := m
  have eq : xs.size+1 - s.fuel = cost xs := by omega
  simp [evaluate,dec,ok,out,eq]

open Functional in
theorem evaluate_wasm (h : checked i = true) (xs : Array UInt8) (small : xs.size ≤ 4096) :
    evaluate i .wasm xs = some ((firstLine xs).toList,cost xs) := by
  obtain ⟨fn,parse,valid⟩ := Wasm.validated_output h xs small (xs.size+1)
    (Wasm.nWasm xs) (Nat.le_refl _)
  have enough : cost xs ≤ xs.size+1 := Nat.succ_le_succ (firstLF_bound xs)
  simp only [Wasm.fulfilled,Wasm.need,Wasm.outputBytes,if_pos enough] at valid
  obtain ⟨v,ok,out,spent⟩ := valid
  let cfg := Wasm.walk xs (Wasm.nWasm xs) (Wasm.start fn xs (xs.size+1))
  have eq : xs.size+1 - cfg.fuel = cost xs := by unfold cfg; omega
  unfold cfg at eq
  simp [evaluate,parse,ok,out,eq]

theorem chunk (h : checked i = true) (engine : Engine) (xs : Bytes)
    (small : xs.length ≤ 4096) :
    evaluate i engine xs.toArray = some (through xs,cost xs.toArray) := by
  have fit : xs.toArray.size ≤ 4096 := by simpa
  rw [← pilot_line]
  cases engine with
  | air => exact evaluate_air h _ fit
  | wasm => exact evaluate_wasm h _ fit

end StreamLine
