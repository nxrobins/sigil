import Functional.Wasm.Prefixes

namespace Functional.Wasm

open Pilot

/-- Read a nonnegative packed result under the one-page ABI. No byte is
    read on an empty result. The output-size limit is the runtime limit. -/
def unpackResult (xs : Array UInt8) (v : Word) : Option (Array UInt8) := do
  guard (v.toNat < 2^63)
  let n := v.toNat % 2^32
  if n = 0 then return #[]
  let ptr := v.toNat / 2^32
  guard (n ≤ 5242880 ∧ ptr+n ≤ 65536)
  return Array.ofFn (fun i : Fin n => (page xs (ptr+i.val)).getD 0)

theorem placed (xs : Array UInt8) (hx : xs.size ≤ 4096) (i : Nat) (hi : i < xs.size) :
    page xs (base+i) = some xs[i] := by
  simp [page, base, show 1024+i < 65536 by omega, show ¬1024+i < 1024 by omega, hi]

theorem unpack_exact (xs : Array UInt8) (hx : xs.size ≤ 4096) (n : Nat) (hn : n ≤ xs.size) :
    unpackResult xs (packed n) = some (xs.extract 0 n) := by
  have hv := packed_exact n (by omega)
  unfold base at hv
  have nonneg : (packed n).toNat < 2^63 := by omega
  have len : (packed n).toNat % 2^32 = n := by omega
  have ptr : (packed n).toNat / 2^32 = base := by unfold base; omega
  by_cases hz : n = 0
  · subst n
    simp [unpackResult, nonneg, guard, len]
  have bounds : n ≤ 5242880 ∧ base+n ≤ 65536 := by unfold base; omega
  simp [unpackResult, nonneg, guard, len, hz, ptr, bounds.1, bounds.2]
  apply Array.ext
  · simp [Nat.min_eq_left hn] <;> omega
  · intro i hi hj
    simp at hi
    simp [placed xs hx i (by omega)]

def need : Subject → Array UInt8 → Nat
  | .echo, _ => 0
  | .line _, xs => cost xs

def outputBytes : Subject → Array UInt8 → Array UInt8
  | .echo, xs => xs
  | .line _, xs => firstLine xs

def fulfilled (s : Subject) (xs : Array UInt8) (b : Nat) (w : Config) : Prop :=
  if need s xs ≤ b then
    ∃ v, w.pc = .halt (.returned v) ∧ unpackResult xs v = some (outputBytes s xs) ∧
      w.fuel + need s xs = b
  else w.pc = .halt .exhausted ∧ w.fuel = 0 ∧ w.trace = paid xs b

theorem validated_output {s : Subject} {a0 a1 a2 selection inner outer : ByteArray}
    (h : check s a0 a1 a2 selection inner outer = true)
    (xs : Array UInt8) (hx : xs.size ≤ 4096) (budget n : Nat) (hn : nWasm xs ≤ n) :
    ∃ fn, readModule inner.data.toList = some fn ∧
      fulfilled s xs budget (walk xs n (start fn xs budget)) := by
  obtain ⟨_,fn,_,_,_,_,_,hb,_,_,_,_,_,hw⟩ :=
    validated_execution h xs hx budget (2*nAir xs) n (Nat.le_refl _) hn
  refine ⟨fn,hb,?_⟩
  rw [hw]
  cases s with
  | echo =>
    simpa [expected, fulfilled, need, outputBytes] using unpack_exact xs hx xs.size (Nat.le_refl _)
  | line l =>
    by_cases hb : cost xs ≤ budget
    · have hs : resultSize xs ≤ xs.size := Nat.min_le_right _ _
      simp [expected, fulfilled, need, outputBytes, answer, hb, Nat.sub_add_cancel hb,
        unpack_exact xs hx _ hs, firstLine]
    · simp [expected, fulfilled, need, answer, hb]

end Functional.Wasm
