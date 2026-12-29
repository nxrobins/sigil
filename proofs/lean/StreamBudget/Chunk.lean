import StreamBudget.Completion
import StreamBudget.Independent
import StreamLine.Witness

namespace StreamBudget
open StreamLine Functional.Pilot

/-- The result of one fresh invocation. No answer on exhaustion, even if
    all the bytes of a delimiter-free input have already been examined. -/
structure Sample where
  answer : Option Bytes
  paid : Nat
  remaining : Nat
  attempts : Nat
  deriving DecidableEq, Repr

def demand (xs : Bytes) := cost xs.toArray

def predict (xs : Bytes) (b : Nat) : Sample :=
  if demand xs ≤ b then ⟨some (through xs),demand xs,b-demand xs,demand xs⟩
  else ⟨none,b,0,b+1⟩

def count : List Functional.Event → Nat
  | [] => 0
  | .debit :: es => count es + 1
  | _ :: es => count es

theorem count_paid (xs n) : count (paid xs n) = n := by
  induction n <;> simp_all [paid,count]

theorem count_final (xs) : count (finalTrace xs) = cost xs := by
  have bound := firstLF_bound xs
  simp only [finalTrace,count]
  split
  · exact count_paid ..
  · rw [count,count_paid,cost];omega

open Functional in
def project (xs : Array UInt8) (w : Wasm.Config) : Option Sample := do
  let units := count w.trace
  match w.pc with
  | .halt (.returned v) =>
    return ⟨some (← Wasm.unpackResult xs v).toList,units,w.fuel,units⟩
  | .halt .exhausted => return ⟨none,units,w.fuel,units+1⟩
  | _ => none

open Functional in
def invoke (i : Image) (engine : Engine) (xs : Bytes) (b : Nat) : Option Sample := do
  let a := xs.toArray
  let state ← match engine with
    | .air => do
      let p ← decode i.a0
      Wasm.observe (Functional.run p (Wasm.nAir a) (Functional.initial p a b))
    | .wasm => do
      let fn ← Wasm.readModule i.inner.data.toList
      some (Wasm.walk a (Wasm.nWasm a) (Wasm.start fn a b))
  project a state

open Functional in
theorem summary {xs : Bytes} (small : xs.length ≤ 4096) (b : Nat) :
    project xs.toArray (Wasm.answer xs.toArray b) = some (predict xs b) := by
  have ok : xs.toArray.size ≤ 4096 := by simpa
  have room : resultSize xs.toArray ≤ xs.toArray.size := Nat.min_le_right _ _
  by_cases h : cost xs.toArray ≤ b
  · have out := Wasm.unpack_exact xs.toArray ok _ room
    change Wasm.unpackResult _ _ = some (firstLine _) at out
    simp [predict,demand,Wasm.answer,h,project,count_final,out,pilot_line]
  · simp [predict,demand,Wasm.answer,h,project,count_paid]

open Functional in
theorem exact_guest {i : Image} (checked : StreamLine.checked i = true) (engine : Engine)
    {xs : Bytes} (small : xs.length ≤ 4096) (b : Nat) :
    invoke i engine xs b = some (predict xs b) := by
  have ok : xs.toArray.size ≤ 4096 := by simpa
  obtain ⟨p,fn,dec,_,_,_,_,parse,_,_,_,_,agree,eq⟩ :=
    Wasm.validated_execution checked xs.toArray ok b (2 * Wasm.nAir xs.toArray)
      (Wasm.nWasm xs.toArray) (Nat.le_refl _) (Nat.le_refl _)
  cases engine <;> simp [invoke,dec,parse,agree,eq,Wasm.expected,summary small]

end StreamBudget
