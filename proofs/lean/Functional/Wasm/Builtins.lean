import Functional.Wasm.SpecTable

namespace Functional.Wasm.Spec.Builtin

open Equation

theorem wrap_mod (n i : Nat) : wrap n i = i % 2^n := by
  simp [wrap,mask,Nat.shiftLeft_eq,Nat.and_two_pow_sub_one_eq_mod]

/-- Unsigned scalar extension cannot select the vector branch. -/
theorem scalar32 : size32 ≠ vectorBits := by decide
theorem scalar8 : 8 ≠ vectorBits := by decide

/-- Count complete octets. Every recursive step of the selected
    reference routine reduces the remaining bit count by eight. -/
def decompose : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, i => low i :: decompose k (rest i)

def assemble (bytes : List Nat) : Nat := bytes.foldr combine 0

theorem least (i : Nat) : low i = i % 256 := by
  exact Nat.and_two_pow_sub_one_eq_mod i 8

theorem next (i : Nat) : rest i = i / 256 := by
  exact Nat.shiftRight_eq_div_pow i 8

theorem join (b a : Nat) : combine b a = b + a * 256 := by
  simp [combine,Nat.shiftLeft_eq]

theorem round_trip (k i : Nat) (hi : i < 256^k) :
    assemble (decompose k i) = i := by
  induction k generalizing i with
  | zero =>
    simp at hi
    subst i
    rfl
  | succ k ih =>
    change combine (low i) (assemble (decompose k (rest i))) = _
    rw [least,next,join,ih]
    · omega
    · rw [Nat.div_lt_iff_lt_mul (by decide)]
      simpa [Nat.pow_succ] using hi

/-- A successful byte slice must have exactly one octet and a unique
    in-range integer whose forward decomposition matches that slice. -/
theorem singleton (b : UInt8) : decompose 1 b.toNat = [b.toNat] := by
  simp [decompose,least,Nat.mod_eq_of_lt b.toNat_lt]

theorem unique (b : UInt8) (i : Nat) (hi : i < 256) :
    decompose 1 i = [b.toNat] ↔ i = b.toNat := by
  constructor
  · intro h
    have h' := round_trip 1 i hi
    rw [h,← singleton b,round_trip 1 b.toNat b.toNat_lt] at h'
    exact h'.symm
  · rintro rfl
    exact singleton b

def inverse (b : UInt8) : Option Nat := do
  guard (b.toNat < byteLimit)
  return assemble [b.toNat]

theorem octet_limit (i : Nat) : i < byteLimit ↔ i < 256 := by rfl

theorem inverse_ok (b : UInt8) :
    inverse b = some b.toNat ∧
    ∀ i < 256, inverse b = some i ↔ decompose 1 i = [b.toNat] := by
  have hi : b.toNat < byteLimit := (octet_limit _).mpr b.toNat_lt
  have h : inverse b = some b.toNat := by
    simp [inverse,hi,guard,← singleton b,round_trip 1 b.toNat b.toNat_lt]
  refine ⟨h,fun i le => ?_⟩
  rw [unique b i le,h,Option.some.injEq,eq_comm]

theorem byte_width : width 8 = 1 := by decide

theorem bounds (i offset size : Nat) :
    exceeds i offset 8 size = true ↔ size ≤ i + offset := by
  simp only [exceeds,decide_eq_true_eq]
  omega

/-- Packed i32.load8_u at offset zero, in the pilot's one-page memory.
    None includes an invalid slice. A successful read keeps both its
    original byte for the observation and its extended numeric result. -/
def read8 (mem : Nat → Option UInt8) (i : Nat) : Option (UInt8 × BitVec 32) := do
  if exceeds i 0 8 Instantiation.pageBytes then none else
    guard (width 8 = 1)
    let b ← mem i
    let n ← inverse b
    return (b,BitVec.ofNat 32 (extendU 8 n scalar8))

theorem read8_eq (mem : Nat → Option UInt8) (i : Nat) (h : 65536 ≤ i → mem i = none) :
    read8 mem i = (mem i).map fun b => (b,BitVec.ofNat 32 b.toNat) := by
  have size : Instantiation.pageBytes = 65536 := rfl
  by_cases hi : 65536 ≤ i
  · simp [read8,bounds,size,hi,h hi]
  · cases hb : mem i with
    | none => simp [read8,bounds,size,hi,byte_width,guard,hb]
    | some b => simp [read8,bounds,size,hi,byte_width,guard,hb,(inverse_ok b).1,extendU]

end Functional.Wasm.Spec.Builtin
