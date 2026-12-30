import ExpressionWasm.Invocation

namespace ExpressionWasm
open Expressions.Air
open BufferCore (State World Heap Event Regs Phase put finish Legal Protected Exit word base
  invalid assign Bin Sections Ty Word Failed start)
open BufferWasm (Val Locals Stack Store Result memory locals initialLocals install kind value
  initial_locals initial_store local_read bit)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

open Expressions (bound)
open ExpressionTyped (duration fee steps cap instanceAt terminal limit stabilized)

theorem time_order (t xs b) : ∀ {i j : Nat}, i ≤ j → time t xs b i ≤ time t xs b j := by
  intro i j le
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [time]; exact Nat.le_trans ih (Nat.le_add_right ..)

theorem elapsed_order (p s) {i j} (h : i ≤ j) : elapsed p s i ≤ elapsed p s j := by
  unfold elapsed
  split <;> try exact Nat.le_refl _
  split <;> try exact Nat.le_refl _
  rename_i blk _
  have split : ((blk.ops.take j).flatMap emit).length =
      ((blk.ops.take i).flatMap emit).length +
      (((blk.ops.take j).drop i).flatMap emit).length := by
    have small : (blk.ops.take j).take i = blk.ops.take i := by simp [List.take_take,h]
    rw [←List.length_append,←List.flatMap_append,←small,List.take_append_drop]
  omega

theorem stamp_order (t) {xs : Array UInt8} (hx : xs.size ≤ bound)
    (b) {k i l j} (h : Earlier (k,i) (l,j)) :
    stamp t xs b k i ≤ stamp t xs b l j := by
  rcases h with lt|⟨eq,le⟩
  · exact Nat.le_trans (stamped t hx b k i).2.1
      (Nat.le_trans (time_order t xs b (show k+1 ≤ l from lt)) (stamped t hx b l j).1)
  · change k = l at eq
    subst k
    exact Nat.add_le_add_left (elapsed_order _ _ le) _

theorem stamp_at_zero (t xs b k) : stamp t xs b k 0 = time t xs b k := by
  unfold stamp elapsed
  repeat' first | rfl | split

theorem stamp_final (t xs b) : stamp t xs b (duration t xs b) 0 = finishTime t xs b :=
  stamp_at_zero t xs b _

theorem stamp_typed (t) {xs : Array UInt8} (hx : xs.size ≤ bound) (b k i) :
    (run t xs b (stamp t xs b k i)).store =
      memory (ExpressionTyped.cut t xs b k i).world := by
  rw [(stamped t hx b k i).2.2]
  exact congrArg memory ((ExpressionTyped.connected t).cuts xs b k i).world.symm

end ExpressionWasm
