import Fallible.Budget

namespace Fallible

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

-- Offsets are relative to a fresh arena following the input. A record's
-- payload starts at offset four, even if the address is not eight-aligned.
def little : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,x => (x % 256) :: little n (x/256)

def unpack : List Nat → Nat
  | [] => 0
  | b::bs => b + 256 * unpack bs

theorem little_width (n x) : (little n x).length = n := by
  induction n generalizing x <;> simp_all [little]

theorem little_exact {n x} (h : x < 256^n) : unpack (little n x) = x := by
  induction n generalizing x with
  | zero => simp [little,unpack] at *; omega
  | succ n ih =>
    rw [Nat.pow_succ] at h
    rw [little,unpack,ih (by omega)]
    omega

def bytes : Event → List Nat
  | .record tag v => little 4 tag ++ little 8 v
  | .emit v => [v % 256]
  | _ => []

def heap (q : Trace) := q.flatMap bytes

theorem heap_width (q) : (heap q).length = size q := by
  induction q with
  | nil => rfl
  | cons e q ih =>
    change (bytes e ++ heap q).length = width e + size q
    rw [List.length_append,ih]
    cases e <;> simp [bytes,width,little_width]

theorem fields {tag v} (ht : tag < 2^32) (hv : v < 2^64) :
    unpack ((bytes (.record tag v)).take 4) = tag ∧
    unpack ((bytes (.record tag v)).drop 4) = v := by
  have h := little_width 4 tag
  rw [bytes,List.take_left' h,List.drop_left' h]
  exact ⟨little_exact (n:=4) ht,little_exact (n:=8) hv⟩

theorem isolated (prior : List Nat) (q r : Trace) (e) :
    let m := prior ++ heap (q ++ e::r)
    m.take (prior.length + size q) = prior ++ heap q ∧
    (m.drop (prior.length + size q)).take (width e) = bytes e := by
  have w : (bytes e).length = width e := by cases e <;> simp [bytes,width,little_width]
  have l : (prior ++ heap q).length = prior.length + size q := by simp [heap_width]
  have row : prior ++ heap (q ++ e :: r) = (prior ++ heap q) ++ (bytes e ++ heap r) := by
    simp [heap,List.flatMap_append]
  rw [row]
  exact ⟨List.take_left' l, by rw [List.drop_left' l,List.take_left' w]⟩

theorem nonoverlap (base : Nat) (a gap : Trace) (e) :
    base + size a + width e ≤ base + size (a ++ e::gap) := by
  rw [size_join]
  change _ ≤ base + (size a + (width e + size gap))
  omega

theorem bounded_prefix {b m q} (prior : List Nat)
    (fit : prior.length + m ≤ 65536) :
    let r := (settle b m q).committed
    (prior ++ heap r).length ≤ 65536 ∧
    (prior ++ heap r).take prior.length = prior ∧
    ∃ rest, heap q = heap r ++ rest := by
  have paid := (ordered b m q).affordable.2
  refine ⟨by rw [List.length_append,heap_width]; omega, List.take_left, ?_⟩
  obtain ⟨tail,h⟩ := prefix_of_run b m q
  exact ⟨heap tail,by simpa only [heap,List.flatMap_append] using congrArg heap h⟩

end Fallible
