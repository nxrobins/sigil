import ExpressionTyped.Prefixes

namespace ExpressionTyped
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase put finish Legal Protected Exit word base
  invalid assign Bin Sections)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

open ExpressionCompiler (terminal_choice denied_heap no_fault replayHeap recover_heap)
open BufferCore (reduced strip spent Coupled)

def cut (g : Guest) (xs : Array UInt8) (b k i : Nat) :=
  within (execute g xs b k) i

structure Safe (g : Guest) (xs : Array UInt8) (b k i : Nat) : Prop where
  legal : Legal xs b (cut g xs b k i).world
  guardrails : Protected xs b (cut g xs b k i).world
  recover : (cut g xs b k i).world.heap = replayHeap xs (cut g xs b k i).world.log
  valid : (cut g xs b k i).phase ≠ .invalid
  room : (cut g xs b k i).phase ≠ .noSpace
  history : Before (cut g xs b k i) (execute g xs b (duration g xs b)).state
  exposed : ∀ ys, readBack (cut g xs b k i) = some ys ↔
    fee g xs ≤ b ∧ steps g xs ≤ k ∧ ys = spec g xs

theorem safe (g) {xs : Array UInt8} (h : xs.size ≤ bound) (b k i) : Safe g xs b k i := by
  have eq := (connected g).cuts xs b k i
  have legal := all_cuts (reference g) xs b k i
  have ok := no_fault (instanceAt g h) b k i
  have key : Same (cut g xs b k i) (point (reference g) (BufferCore.start xs b) k i) := eq
  have here : Legal xs b (cut g xs b k i).world := key.world.symm ▸ legal
  refine ⟨here,BufferCore.protected_world h here,recover_heap here,?_,?_,?_,?_⟩
  · rw [key.phase];split <;> simp_all
  · rw [key.phase];split <;> simp_all
  · unfold Before cut
    rw [eq.world,(pairs ((connected g).steps xs b _)).world,terminal g h b (Nat.le_refl _)]
    exact final_log g h b k i
  intro ys
  rw [key.result,point,cut_exposure]
  exact delivers g h b k ys

theorem ended_iff (g) {xs : Array UInt8} (h : xs.size ≤ bound) (b k) :
    Ended (execute g xs b k).state ↔ duration g xs b ≤ k := by
  rw [←limit g h b k]
  unfold Ended
  rw [(pairs ((connected g).steps xs b k)).phase]
  cases (trace g xs b k).phase <;> simp

theorem refused_iff (g) {xs : Array UInt8} (h : xs.size ≤ bound) (b k) :
    (execute g xs b k).state.phase = .refused ↔ b < fee g xs ∧ duration g xs b ≤ k := by
  constructor
  · intro denied
    have time := (ended_iff g h b k).mp (by simp [Ended,denied])
    refine ⟨?_,time⟩
    apply Classical.byContradiction
    intro enough
    have le : fee g xs ≤ b := by omega
    rw [funded_time g h le] at time
    have ok := (visible g h b k (spec g xs)).mpr ⟨le,time,rfl⟩
    simp [readBack,denied] at ok
  rintro ⟨short,time⟩
  have ph := ((instanceAt g h).short b short 0).1
  rw [Nat.add_zero] at ph
  rw [(pairs ((connected g).steps xs b k)).phase,terminal g h b time,ph]

theorem retained (g) {xs : Array UInt8} (h : xs.size ≤ bound) {b k}
    (short : b < fee g xs) (time : duration g xs b ≤ k) :
    let s := (execute g xs b k).state
    let prior := strip (fee g xs-b) (settled g xs).world.log
    s.phase = .refused ∧ s.world.fuel = 0 ∧ s.world.log = .refused :: prior ∧
      spent prior = b ∧ s.world.heap = replayHeap xs prior ∧ readBack s = none := by
  have valid := instanceAt g h
  obtain ⟨_,remaining,log⟩ := valid.short b short 0
  obtain ⟨heap,cost,noneOut⟩ := denied_heap valid short 0
  have eq := pairs ((connected g).steps xs b k)
  refine ⟨(refused_iff g h b k).mpr ⟨short,time⟩,?_⟩
  rw [eq.world,eq.result,terminal g h b time]
  exact ⟨remaining,log,cost,heap,noneOut⟩

end ExpressionTyped
