import ExpressionTyped.Trace

namespace ExpressionTyped
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase put finish Legal Protected Exit word base
  invalid assign Bin Sections)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

open ExpressionCompiler (terminal_choice denied_heap no_fault replayHeap recover_heap)
open BufferCore (reduced strip spent Coupled)

def cost : Guest → Bytes → Nat
  | .interpreter => ExpressionInterpreter.fee
  | .compiler => ExpressionCompiler.fee

abbrev fee (g : Guest) (xs : Array UInt8) := cost g (bytes xs)
abbrev cap (g : Guest) (xs : Array UInt8) := clock g (fee g xs)

theorem instanceAt (g) {xs : Array UInt8} (small : xs.size ≤ bound) :
    Instance g xs (fee g xs) (cap g xs) := by
  cases g
  · exact ExpressionInterpreter.all_inputs small
  exact ExpressionCompiler.all_inputs small

-- Count executed blocks, including the last block that returns or
-- refuses. The proof below establishes that this search never truncates.
def count (g : Guest) : Nat → State → Nat
  | 0,_ => 0
  | n+1,s => match s.phase with
    | .live _ => count g n (tick (reference g).meter false s) + 1
    | _ => 0

def duration (g : Guest) (xs : Array UInt8) (b : Nat) :=
  count g (cap g xs) (BufferCore.start xs b)

theorem count_exact {g : Guest} {s : State} {n : Nat}
    (ends : Ended (runAt (reference g).meter false n s)) (k) :
    Ended (runAt (reference g).meter false k s) ↔ count g n s ≤ k := by
  induction n generalizing s k with
  | zero =>
    have h : Ended s := ends
    rw [stable h,count]
    exact iff_of_true h (Nat.zero_le _)
  | succ n ih =>
    by_cases done : Ended s
    · have eq : count g (n+1) s = 0 := by
        rw [count];split
        · exact False.elim (done _ (by assumption))
        rfl
      rw [stable done,eq];exact iff_of_true done (Nat.zero_le _)
    obtain ⟨i,live⟩ : ∃ i, s.phase = .live i := by
      cases ph : s.phase with
      | live i => exact ⟨i,rfl⟩
      | _ => exact False.elim (done (by simp [Ended,ph]))
    rw [count,live]
    cases k with
    | zero => exact iff_of_false done (by simp)
    | succ k =>
      change Ended (runAt _ _ k _) ↔ _+1 ≤ k+1
      exact (ih ends k).trans Nat.succ_le_succ_iff.symm

theorem stabilized (g) {xs : Array UInt8} (small : xs.size ≤ bound) (b) :
    Ended (trace g xs b (cap g xs)) := by
  have valid := instanceAt g small
  by_cases h : fee g xs ≤ b
  · exact stops (valid.funded b h 0).2.2.2
  have eq := (valid.short b (by omega) 0).1
  intro i
  rw [Nat.add_zero] at eq
  rw [eq];simp

theorem limit (g) {xs : Array UInt8} (small : xs.size ≤ bound) (b k) :
    Ended (trace g xs b k) ↔ duration g xs b ≤ k :=
  count_exact (stabilized g small b) k

theorem terminal (g) {xs : Array UInt8} (small : xs.size ≤ bound) (b) {k}
    (ok : duration g xs b ≤ k) : trace g xs b k = trace g xs b (cap g xs) := by
  have h := done_later ((limit g small b k).mpr ok) (cap g xs)
  rw [Nat.add_comm,done_later (stabilized g small b)] at h
  exact h.symm

theorem faster (g) {xs : Array UInt8} (small : xs.size ≤ bound) {a b} (le : a ≤ b) :
    duration g xs a ≤ duration g xs b := by
  have done := (limit g small b _).mpr (Nat.le_refl _)
  apply (limit g small a _).mp
  have c := trace_cost g xs le (duration g xs b)
  unfold Coupled at c
  split at c
  · rw [c]; exact done
  intro i;rw [c.1];simp

theorem funded_time (g) {xs : Array UInt8} (small : xs.size ≤ bound) {b}
    (le : fee g xs ≤ b) : duration g xs b = duration g xs (fee g xs) := by
  refine Nat.le_antisymm ?_ (faster g small le)
  apply (limit g small b _).mp
  have done := (limit g small (fee g xs) _).mpr (Nat.le_refl _)
  have c := trace_cost g xs le (duration g xs (fee g xs))
  unfold Coupled at c
  split at c
  · rw [c] at done; exact done
  have result := (terminal_choice (instanceAt g small) _ _ done).resolve_right
    (fun h => (Nat.lt_irrefl _) h.1)
  have yes := result.2
  simp [readBack,c.1] at yes

end ExpressionTyped
