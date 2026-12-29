import RecursiveWasm.Output
import RecursiveWasm.Typing

namespace RecursiveWasm
open CodecWasm
open RecursiveCalls hiding word
open DirectCalls

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

open Codec (Bytes Byte)
abbrev Binary := Functional.Wasm.Bytes

-- Offline selection only. No host, signing, fallback or executable path.
def inspect (rows : Rows) (raw : Binary) : Option Module := do
  guard (exactImage rows)
  let m ← canonical raw
  guard (valid m && decide (m = fromAIR))
  return m

theorem selection_iff {rows raw m} :
    inspect rows raw = some m ↔ rows = expected ∧ raw = encode fromAIR ∧ m = fromAIR := by
  by_cases h : rows = expected
  · subst rows
    have image : exactImage expected = true := decide_eq_true rfl
    cases c : canonical raw with
    | none =>
      have ne : raw ≠ encode fromAIR := fun e => by rw [e,roundtrip.1] at c; contradiction
      simp [inspect,image,c,ne]
    | some a =>
      by_cases e : a = fromAIR
      · subst a
        have same := (recovered c).2.symm
        rw [same]
        simp [inspect,image,roundtrip.1,guest_valid,guard]
        exact eq_comm
      have ne : raw ≠ encode fromAIR := fun z => by
        rw [z,roundtrip.1] at c
        exact e (Option.some.inj c).symm
      simp [inspect,image,c,e,ne,guard]
      exact nofun
  simp [inspect,exactImage,h,guard]
  exact nofun

def researchOutput (rows : Rows) (raw : Binary) (xs : Bytes) (b n : Nat) : Option Bytes := do
  guard (xs.length ≤ 4096)
  let m ← inspect rows raw
  expose (install xs) xs.length (evaluate m xs b n).1

theorem visibility (rows raw xs b n) :
    researchOutput rows raw xs b n =
      if rows = expected ∧ raw = encode fromAIR ∧ xs.length ≤ 4096 ∧
          time xs b ≤ n ∧ cost xs ≤ b then some (RecursiveCalls.payload xs) else none := by
  unfold researchOutput
  by_cases bound : xs.length ≤ 4096
  · cases sel : inspect rows raw with
    | none =>
      have ne : ¬ (rows = expected ∧ raw = encode fromAIR) := by
        rintro ⟨a,v⟩
        have y := selection_iff.mpr ⟨a,v,rfl⟩
        rw [sel] at y
        contradiction
      have no : ¬ (rows = expected ∧ raw = encode fromAIR ∧ xs.length ≤ 4096 ∧
          time xs b ≤ n ∧ cost xs ≤ b) := fun h => ne ⟨h.1,h.2.1⟩
      rw [if_neg no]
      simp [guard,bound]
    | some m =>
      obtain ⟨rfl,rfl,rfl⟩ := selection_iff.mp sel
      simp [bound,guard,output bound]
  simp [bound,guard]

structure Verified (rows : Rows) (raw : Binary) (m : Module) : Prop where
  lowerEvidence : RecursiveCalls.Evidence rows
  decoded : decode raw = some m
  canonicalBytes : encode m = raw
  grammar : Encoded m raw
  types : Validated m
  link : m = fromAIR
  trace : ∀ xs : Bytes, xs.length ≤ 4096 → ∀ b n,
    let z := evaluate m xs b n
    z.2 = (schedule xs b).take n ∧ (Running z.1 ↔ n < time xs b) ∧
      (time xs b ≤ n → z.1 = outcome xs b)
  safety : ∀ xs : Bytes, xs.length ≤ 4096 → ∀ b n,
    let z := evaluate m xs b n
    z.1 ≠ .trap ∧ Within 257 z.2 ∧ balance z.1 + spent z.2 = b ∧
      (z.2.filterMap readLog).IsPrefix (readFirst xs).toList
  total : ∀ xs : Bytes, xs.length ≤ 4096 → ∀ b n, time xs b ≤ n →
    spent (evaluate m xs b n).2 = min b (cost xs)
  agreement : ∀ l xs b n past o, denote rows l xs ⟨b,past⟩ = some o → time xs b ≤ n →
    summarize past (evaluate m xs b n) = o
  refusal : ∀ x : Byte, ∀ xs : Bytes, (x::xs).length ≤ 4096 → ∀ b, b ≤ x.val →
    ∃ r f, (evaluate m (x::xs) b (21+18*b)).1 = .exhausted r f ∧
      r.length = b ∧ upcoming f = some (b%2,x.val-b)
  visible : ∀ xs : Bytes, xs.length ≤ 4096 → ∀ b n,
    expose (install xs) xs.length (evaluate m xs b n).1 =
      if time xs b ≤ n ∧ cost xs ≤ b then some (RecursiveCalls.payload xs) else none

theorem checked {rows raw m} (h : inspect rows raw = some m) : Verified rows raw m := by
  obtain ⟨rfl,rfl,rfl⟩ := selection_iff.mp h
  have exactRows : exactImage expected = true := decide_eq_true rfl
  exact ⟨RecursiveCalls.sound exactRows,(recovered roundtrip.1).1,rfl,guest_bytes,
    validation guest_valid,rfl,fun xs bound b n => cut xs b n bound,
    fun _ h b n => safe_prefix h b n,fun _ h _ _ enough => payment_total h enough,
    fun _ _ _ _ _ _ den enough => typed_agreement exactRows den enough,
    fun _ _ h _ low => refusal_site h low,fun _ h b n => output h b n⟩

end RecursiveWasm
