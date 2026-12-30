import CodecTyped.Outcome

namespace Codec.Typed
open Air

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

open Loops

def observe (t : Tool) (xs : Array Byte) (b k i : Nat) :=
  within t (execute t xs b k) i

def atEnd (t : Tool) (xs : Array Byte) (b : Nat) :=
  (execute t xs b (schedule t xs).ticks).state

structure Safe (t : Tool) (xs : Array Byte) (b k : Nat) (s : State) : Prop where
  allowed : Allowed t xs b s.world
  clean : s.phase ≠ .fault ∧ s.phase ≠ .noSpace
  trace : ∃ d, (atEnd t xs b).world.log = d ++ s.world.log
  memory : s.world.output = image (delta xs) s.world.log
  result : ∀ ys, readResult s = some ys ↔
    (schedule t xs).fee ≤ b ∧ (schedule t xs).ticks ≤ k ∧ ys = t.compute xs.toList

theorem safe {t xs} (hx : Array.size xs ≤ Tool.limit t) (b k i : Nat) :
    Safe t xs b k (observe t xs b k i) := by
  have check := connected t
  have last := pairs (check.steps xs b (schedule t xs).ticks)
  have h := endpoint t b hx
  have endPhase :
      (∃ v, (reached t xs b (schedule t xs).ticks).phase = .done v) ∨
      (reached t xs b (schedule t xs).ticks).phase = .exhausted := by
    by_cases ok : (schedule t xs).fee ≤ b
    · exact .inl ⟨_,(h.full ok).2.1⟩
    exact .inr (h.short (by omega)).1
  obtain ⟨f,n,_,log⟩ := never_failed endPhase k i
  have cutEq := check.cuts xs b k i
  unfold observe
  constructor
  · rw [cutEq.world]
    exact every_prefix ..
  · rw [cutEq.phase]
    split <;> simp_all only [ne_eq,reduceCtorEq,not_false_eq_true,and_self]
  · unfold atEnd
    rw [last.world,cutEq.world]
    exact log
  · rw [cutEq.world]
    exact memory_prefix ..
  intro ys
  rw [cutEq.result,h.visible]

theorem refusal {t xs} (hx : Array.size xs ≤ Tool.limit t) {b : Nat}
    (low : b < (schedule t xs).fee) :
    let p := schedule t xs
    let events := strip (p.fee-b) p.log
    let s := atEnd t xs b
    s.phase = .exhausted ∧ readResult s = none ∧ s.world.credit = 0 ∧
      s.world.log = .refused::events ∧ s.world.output = image (delta xs) events := by
  obtain ⟨phase,credit,log⟩ := (endpoint t b hx).short low
  have sameEnd := pairs ((connected t).steps xs b (schedule t xs).ticks)
  have mem := memory_prefix t xs b (schedule t xs).ticks 0
  simp only [cut,phase,log] at mem
  dsimp only [atEnd]
  rw [sameEnd.phase,sameEnd.world,sameEnd.result,phase]
  exact ⟨rfl,by simp [readResult,phase],credit,log,mem⟩

theorem successful {t xs} (hx : Array.size xs ≤ Tool.limit t) {b : Nat}
    (enough : (schedule t xs).fee ≤ b) :
    (atEnd t xs b).phase = .done (pointer t xs) ∧
      (atEnd t xs b).world = expected t xs b (schedule t xs) := by
  have eq := pairs ((connected t).steps xs b (schedule t xs).ticks)
  obtain ⟨_,done,mem⟩ := (endpoint t b hx).full enough
  unfold atEnd
  rw [eq.phase,eq.world,done]
  exact ⟨rfl,mem⟩

end Codec.Typed
