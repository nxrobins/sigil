import Functional.Pilot.Check

namespace StreamLine
abbrev Bytes := List UInt8

/-- Specification on bytes actually transferred, independent of chunking. -/
def through : Bytes → Bytes
  | [] => []
  | x :: xs => x :: if x = 10 then [] else through xs

/-- One local buffer scan, including the first LF. -/
def scan (xs : Bytes) := xs.take (xs.findIdx (· == 10) + 1)

theorem scan_eq (xs : Bytes) : scan xs = through xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold scan at *
    by_cases h : x = 10
    · simp [through,h,List.findIdx_cons]
    · simp [through,h,List.findIdx_cons,show (x == 10) = false by simpa using h,ih]

theorem through_clear {xs : Bytes} (h : 10 ∉ xs) (ys : Bytes) :
    through (xs ++ ys) = xs ++ through ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons,not_or] at h
    simp [through,Ne.symm h.1,ih h.2]

theorem through_found {xs : Bytes} (h : 10 ∈ xs) (ys : Bytes) :
    through (xs ++ ys) = through xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl|p
    · simp [through]
    · simp [through,ih p]

theorem through_lf (xs : Bytes) : 10 ∈ through xs ↔ 10 ∈ xs := by
  induction xs with
  | nil => simp [through]
  | cons x xs ih => by_cases hx : x = 10 <;> simp [through,hx,ih]

theorem through_prefix (xs : Bytes) : through xs <+: xs := by
  rw [← scan_eq]
  exact List.take_prefix ..

theorem through_nonempty {xs : Bytes} (h : xs ≠ []) : through xs ≠ [] := by
  cases xs with
  | nil => contradiction
  | cons => simp [through]

open Functional.Pilot in
theorem pilot_line (xs : Bytes) : (firstLine xs.toArray).toList = through xs := by
  rw [← scan_eq]
  simp only [firstLine,resultSize,cost,firstLF,Array.toList_extract,
    List.findIdx_toArray,List.size_toArray,List.toList_toArray,List.extract_eq_take_drop,
    Nat.sub_zero,List.drop_zero,scan,List.take_eq_take_iff]
  omega

end StreamLine
