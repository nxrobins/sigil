import BufferCore.Maps

namespace BufferCore
namespace Counting
open Transform

def freq (xs : Array UInt8) (i j : Nat) :=
  (xs.toList.take i).count (UInt8.ofNat j)

def count (xs : Array UInt8) (j : Nat) := xs.toList.count (UInt8.ofNat j)

theorem bounded (xs : Array UInt8) (i j : Nat) : freq xs i j ≤ i :=
  Nat.le_trans List.count_le_length (by simp; omega)

theorem full (xs : Array UInt8) (j : Nat) : freq xs xs.size j = count xs j := by
  unfold freq count
  rw [List.take_of_length_le (by simp)]

theorem small {i : Nat} (hi : i < 256) : (UInt8.ofNat i).toNat = i := by
  rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hi]

theorem next {xs : Array UInt8} {i j : Nat} (hi : i < xs.size) (hj : j < 256) :
    freq xs (i+1) j = freq xs i j + if xs[i].toNat = j then 1 else 0 := by
  have e : xs[i] = UInt8.ofNat j ↔ xs[i].toNat = j := by
    rw [← UInt8.toNat_inj,small hj]
  simp [freq,List.take_succ_eq_append_getElem (l := xs.toList) (i := i) (by simpa),
    List.count_cons,e]

def buckets (xs : Array UInt8) : Nat → List UInt8
  | 0 => []
  | j+1 => buckets xs j ++ List.replicate (count xs j) (UInt8.ofNat j)

def sorted (xs : Array UInt8) := (buckets xs 256).toArray

theorem multiplicity (xs : Array UInt8) (j : Nat) (hj : j ≤ 256) (v : UInt8) :
    (buckets xs j).count v = if v.toNat < j then xs.toList.count v else 0 := by
  induction j with
  | zero => simp [buckets]
  | succ j ih =>
    rw [buckets,List.count_append,List.count_replicate,ih (by omega)]
    by_cases h : v.toNat = j
    · subst j
      simp [count]
    have ne : UInt8.ofNat j ≠ v := by
      rw [Ne,← UInt8.toNat_inj,small (by omega)]
      omega
    simp [ne]
    split <;> split <;> omega

theorem perm (xs : Array UInt8) : (buckets xs 256).Perm xs.toList := by
  apply List.perm_iff_count.mpr
  intro v
  exact (multiplicity xs 256 (by decide) v).trans (if_pos v.toNat_lt)

theorem ordered (xs : Array UInt8) (j : Nat) (hj : j ≤ 256) :
    (buckets xs j).Pairwise (· ≤ ·) ∧ ∀ v ∈ buckets xs j, v.toNat < j := by
  induction j with
  | zero => simp [buckets]
  | succ j ih =>
    obtain ⟨ok,lt⟩ := ih (by omega)
    have h := small (show j < 256 by omega)
    rw [buckets,List.pairwise_append]
    simp only [List.mem_replicate,List.pairwise_replicate,List.mem_append]
    refine ⟨⟨ok,.inr (by simp),?_⟩,?_⟩
    · rintro a ha b ⟨_,rfl⟩
      rw [UInt8.le_iff_toNat_le,h]
      exact Nat.le_of_lt (lt _ ha)
    · rintro a (ha|⟨_,rfl⟩)
      · exact Nat.lt_succ_of_lt (lt _ ha)
      · omega

theorem size (xs : Array UInt8) : (buckets xs 256).length = xs.size := by
  simpa using (perm xs).length_eq

theorem shorter (xs : Array UInt8) (j : Nat) (hj : j ≤ 256) :
    (buckets xs j).length ≤ xs.size := by
  have mono (n : Nat) (hn : j ≤ n) : (buckets xs j).length ≤ (buckets xs n).length := by
    induction n with
    | zero => simp [show j = 0 by omega]
    | succ n ih =>
      by_cases eq : j = n+1
      · simp [eq]
      have := ih (by omega)
      rw [buckets,List.length_append]
      omega
  exact Nat.le_trans (mono 256 hj) (Nat.le_of_eq (size xs))

theorem room (xs : Array UInt8) (j : Nat) (hj : j < 256) :
    (buckets xs j).length + count xs j ≤ xs.size := by
  simpa [buckets] using shorter xs (j+1) hj

theorem specification (xs : Array UInt8) :
    (sorted xs).size = xs.size ∧ (sorted xs).toList.Pairwise (· ≤ ·) ∧
    ∀ v, (sorted xs).toList.count v = xs.toList.count v := by
  simp only [sorted,List.size_toArray]
  exact ⟨size xs,(ordered xs 256 (by decide)).1,List.perm_iff_count.mp (perm xs)⟩

end Counting
end BufferCore
