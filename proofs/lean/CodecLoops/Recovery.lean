import CodecLoops.Order

namespace Codec.Loops
open Air

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

-- Recover a contiguous initialized prefix from an ordered write history.
theorem push_suffix {z old : History} {x : Event} (h : ∃ d, z = d ++ old) :
    ∃ d, x :: z = d ++ old := by obtain ⟨d,rfl⟩ := h; exact ⟨x::d,rfl⟩

theorem concat_suffix {z old pre : History} (h : ∃ d, z = d ++ old) :
    ∃ d, pre ++ z = d ++ old := by
  obtain ⟨d,rfl⟩ := h
  exact ⟨pre++d,by rw [List.append_assoc]⟩

theorem first_debit (t : Kind) (xs : Array Byte) (i j : Nat) (l : History) (ys : Bytes) :
    ∃ d, events t xs i j l ys = d ++ .debit :: l := by
  match ys with
  | [] => exact ⟨[], rfl⟩
  | [a] | [a,b] =>
    cases t <;> unfold events
    all_goals
      simp only [lone,pair,pad,send,fetch]
      repeat' first | exact ⟨[], rfl⟩ | apply push_suffix
  | a::b::c::tail =>
    obtain ⟨d,h⟩ := first_debit t xs (i+3) (j+4) (triple t xs i j a b c l) tail
    rw [events,h]
    apply concat_suffix
    cases t <;> simp only [triple,send,fetch]
    all_goals repeat' first | exact ⟨[],rfl⟩ | apply push_suffix

theorem unpay {n : Nat} (z old : History) (h : n ≤ spent z) :
    ∃ d e : History, z = d ++ e ∧ strip n (z++old) = e++old := by
  induction z generalizing n with
  | nil =>
    have : n = 0 := Nat.eq_zero_of_le_zero h
    subst n; exact ⟨[],[],rfl,by simp [strip]⟩
  | cons v z ih =>
    cases n with
    | zero => exact ⟨[],v::z,rfl,by simp [strip]⟩
    | succ n =>
      cases v <;> simp only [spent] at h
      · obtain ⟨d,e,g,j⟩ := ih (n:=n) (by omega)
        exact ⟨_::d,e,by rw [g]; rfl,j⟩
      all_goals
        obtain ⟨d,e,g,j⟩ := ih h
        exact ⟨_::d,e,by rw [g]; rfl,j⟩

theorem cellLen (b : Nat) (ys : Bytes) : (cells b ys).length = ys.length := by
  induction ys generalizing b <;> simp_all [cells]

theorem cellSnoc (b : Nat) (ys : Bytes) (x : Byte) :
    cells b (ys++[x]) = cells b ys ++ [(b+ys.length,x)] := by
  induction ys generalizing b with
  | nil => rfl
  | cons y ys ih =>
    simp [cells,ih]
    omega

theorem takeCells (b : Nat) (ys : Bytes) (k : Nat) :
    (cells b ys).take k = cells b (ys.take k) := by
  induction ys generalizing b k with
  | nil => simp [cells]
  | cons y ys ih =>
    cases k <;> simp [cells,ih]

theorem recover (base cap : Nat) (z : History) (ys : Bytes)
    (one : z.filterMap alloc = [])
    (linear : z.filterMap output = (cells base ys).reverse)
    (fit : ys.length ≤ cap) :
    image base (z++[.alloc base cap]) = some (filled ys cap) := by
  induction z generalizing ys with
  | nil =>
    have h := congrArg List.length linear
    simp [cellLen] at h
    have nil : ys = [] := List.length_eq_zero_iff.mp h.symm
    subst ys
    simp [image,empty]
  | cons e z ih =>
    cases e <;> simp only [List.filterMap_cons,alloc,output] at one linear
    all_goals try exact ih _ one linear fit
    · contradiction
    rename_i p x
    have hh : ∃ zs, ys = List.reverse zs := ⟨ys.reverse,by simp⟩
    obtain ⟨zs,rfl⟩ := hh
    cases zs with
    | nil => simp [cells] at linear
    | cons y tail =>
      rw [List.reverse_cons] at linear fit ⊢
      generalize tail.reverse = ys at *
      simp [cellSnoc,List.reverse_append] at linear
      obtain ⟨⟨rfl,rfl⟩,h⟩ := linear
      simp at fit
      simp only [List.cons_append,image,ih _ one h (by omega)]
      simp [push,show ys.length < cap by omega]

end Codec.Loops
