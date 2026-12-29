import RecursiveWasm.Execution

namespace RecursiveWasm
open CodecWasm
open RecursiveCalls hiding word
open DirectCalls

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

open Codec (Byte Bytes)

-- Read-only diagnostic at the stopped debit. It does not enter a
-- function, perform the following get, or change the operand stack.
def upcoming (f : Frame) : Option (Nat × Nat) := do
  let .op (.call 0) (.op (.get j) (.op (.call k) _)) := f.pc.code | none
  let [.i32 1] := f.stack | none
  guard (k = 8 ∨ k = 9)
  let .i64 v ← f.locals j | none
  return (k-8,v.toNat)

theorem next_helper (i x) (hi : i < 2) (hx : x < 256) :
    upcoming (waiting i x) = some (1-i,x) := by
  have h : upcoming (waiting i x) = some (1-i,(word x).toNat) := by
    have choices : i = 0 ∨ i = 1 := by omega
    rcases choices with rfl|rfl <;> rfl
  rw [word_eq (by omega : x < 2^64)] at h
  exact h

theorem next_after (i x b) (hi : i < 2) (hx : x < 256) (low : b < x) :
    upcoming (blockedAt i x b) = some ((i+b+1)%2,x-(b+1)) := by
  induction b generalizing i x with
  | zero =>
    rw [blockedAt,next_helper _ _ hi (by omega)]
    congr 2
    omega
  | succ b ih =>
    rw [blockedAt,ih (1-i) (x-1) (by omega) (by omega) (by omega)]
    congr 2 <;> omega

theorem diagnostic (n x b) (hx : x < 256) (low : b ≤ x) :
    upcoming (stopFrame n x b) = some (b%2,x-b) ∧ (leftOpen n x b).length = b := by
  cases b with
  | zero =>
    have h : upcoming (initialDebit n x) = some (0,(word x).toNat) := by rfl
    rw [word_eq (by omega : x < 2^64)] at h
    exact ⟨h,rfl⟩
  | succ b =>
    simp only [stopFrame,next_after 0 x b (by decide) hx low,Nat.zero_add,leftOpen,
      open_depth,List.length_cons,List.length_nil]
    exact ⟨trivial,Nat.add_comm _ _⟩

theorem first_byte (x : Byte) (xs) : install (x::xs) 1024 = x := rfl

theorem refusal_site {x : Byte} {xs} (bound : List.length (x::xs) ≤ 4096)
    {b} (low : b ≤ x.val) :
    ∃ r f, (steps fromAIR (install (x::xs)) (21+18*b) (start fromAIR (xs.length+1) b)).1 =
        .exhausted r f ∧ r.length = b ∧ upcoming f = some (b%2,x.val-b) := by
  have eq := (cut (x::xs) b (21+18*b) bound).2.2 (by simp [time,low])
  rw [outcome,if_pos low] at eq
  obtain ⟨target,len⟩ := diagnostic (xs.length+1) x.val b x.isLt low
  exact ⟨_,_,eq,len,target⟩

end RecursiveWasm
