import CodecWasm.Frame

namespace CodecWasm
open Codec (Tool)
open Codec.Air

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def correct (t : Tool) (x : Nat) :=
  (complete 144 (enter (candidate t).auxiliary (word x))).any
    fun z => decide (z.1 ≤ 144 ∧ z.2.toNat = summary t x)

def allCalls (t : Tool) :=
  (List.range (domain t)).all (correct t)

set_option maxHeartbeats 60000000

theorem calls (t : Tool) : allCalls t = true := by
  cases t <;> decide +kernel

theorem returns {t x} (h : x < domain t) :
    ∃ k y, complete 144 (enter (candidate t).auxiliary (word x)) = some (k,y) ∧
      k ≤ 144 ∧ y.toNat = summary t x := by
  have ok := List.all_eq_true.mp (calls t) x (List.mem_range.mpr h)
  unfold correct at ok
  cases eq : complete 144 (enter (candidate t).auxiliary (word x)) with
  | none => rw [eq] at ok; contradiction
  | some z =>
    obtain ⟨k,y⟩ := z
    rw [eq] at ok
    exact ⟨k,y,rfl,of_decide_eq_true ok⟩

end CodecWasm
