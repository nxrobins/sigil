import RecursiveWasm.Agreement

namespace RecursiveWasm
open CodecWasm
open RecursiveCalls hiding word
open DirectCalls

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

open Codec (Byte Bytes)

def Within (b : Nat) (xs : Tape) := ∀ t ∈ xs, t.1 ≤ b

theorem together {b xs ys} : Within b (xs ++ ys) ↔ Within b xs ∧ Within b ys := by
  simp [Within]
  grind

theorem same_depth {d b} (h : d ≤ b) (n) : Within b (quiet d n) := by
  intro t m
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp m
  exact h

theorem down_bound {d b} (h : d ≤ b) (i x) : Within b (descent d i x) := by
  apply together.mpr
  exact ⟨same_depth h _,by simp [Within,h]⟩

theorem success_depth (i x d b) (h : d+x ≤ b) : Within b (won i d x) := by
  have bound : d ≤ b := by omega
  induction x generalizing i d with
  | zero =>
    rw [won,leafTicks,together]
    exact ⟨same_depth bound _,by simp [Within,bound]⟩
  | succ x ih =>
    rw [won,together,together,ascent,together]
    exact ⟨⟨down_bound bound _ _,ih _ _ (by omega) (by omega)⟩,
      same_depth bound _,by simp [Within,bound]⟩

theorem failure_depth (i x d b n) (h : d+n ≤ b) : Within b (lost i d x n) := by
  induction n generalizing i d x with
  | zero =>
    rw [lost,failed,together]
    exact ⟨same_depth h _,by simp [Within]; exact h⟩
  | succ n ih =>
    rw [lost,together]
    exact ⟨down_bound (by omega) _ _,ih _ _ _ (by omega)⟩

theorem depth_bound (xs b) : Within 257 (schedule xs b) := by
  cases xs with
  | nil => simp [schedule,Within,emptyTape,quiet]
  | cons x xs =>
    have start : Within 257 (paidTape x) := by
      simp [Within,paidTape,beforePay,loadedTicks,quiet ]
    rw [schedule]
    split
    · cases b with
      | zero => simp [Within,badTape,zeroTape,beforePay,loadedTicks,quiet ]
      | succ b => exact together.mpr ⟨start,failure_depth 0 _ _ _ _ (by omega)⟩
    rw [goodTape,together,together]
    exact ⟨⟨start,success_depth 0 x.val _ _ (by omega)⟩,
      by simp [Within,lastTicks,quiet ]⟩

theorem steps_bound (xs b) : time xs b ≤ 5397 := by
  cases xs with
  | nil => simp [time]
  | cons x xs => rw [time]; split <;> omega

end RecursiveWasm
