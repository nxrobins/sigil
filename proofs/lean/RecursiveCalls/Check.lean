import RecursiveCalls.Reuse

namespace RecursiveCalls
open Codec.Air
open DirectCalls

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

-- The snapshot is only a change detector. Admission to this research
-- model also checks nonempty, resolved roots and the whole group anew.
def linked (g : Graph) (r : Ranks) (roots : List Nat) :=
  certify g r && decide (0 < roots.length ∧ roots.length ≤ 256) &&
    roots.all (· < g.length)

def checkGroup (g : Graph) (r : Ranks) (roots : List Nat) (saved : Saved) : Option Runner :=
  if linked g r roots && matchesGroup g r roots saved then
    some (executeGroup g 4096)
  else none

theorem accepted {g r roots saved run}
    (pass : checkGroup g r roots saved = some run) :
    linked g r roots = true ∧ saved = capture g r roots ∧
      run = executeGroup g 4096 ∧ Realizes (lookup g) run ∧
      ∀ i, Reaches g roots i → i < g.length := by
  unfold checkGroup at pass
  split at pass
  · rename_i ok
    cases pass
    have both := Bool.and_eq_true_iff.mp ok
    have valid := Bool.and_eq_true_iff.mp both.1
    have cert := (Bool.and_eq_true_iff.mp valid.1).1
    have eq := of_decide_eq_true both.2
    refine ⟨both.1,eq.2,rfl,realizes cert,fun i path => ?_⟩
    induction path with
    | initial root => exact of_decide_eq_true (List.all_eq_true.mp valid.2 _ root)
    | edge _ edge _ =>
      unfold children at edge
      split at edge
      · contradiction
      rename_i d atId
      have shapeOK := (node cert atId).1
      unfold shape at shapeOK
      exact of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp shapeOK).2 _ edge)
  contradiction

theorem refresh {g r roots saved run}
    (pass : checkGroup g r roots saved = some run) (u s ys) :
    (∃ fresh, checkGroup u s ys saved = some fresh) ↔
      linked u s ys = true ∧ roots = ys ∧ Stable g u r s roots := by
  obtain ⟨old,rfl,_⟩ := accepted pass
  have size {g r roots} (v : linked g r roots = true) : g.length ≤ 256 := by
    simp only [linked,certify,Bool.and_eq_true,decide_eq_true_eq] at v
    exact v.1.1.1.2.1
  unfold checkGroup
  split
  · rename_i ok
    simp only [Bool.and_eq_true,match_iff (size old)] at ok
    exact iff_of_true ⟨_,rfl⟩ ⟨ok.1,ok.2.2⟩
  rename_i bad
  simp only [Bool.and_eq_true,match_iff (size old)] at bad
  exact iff_of_false (by simp) fun ok => bad ⟨ok.1,size ok.1,ok.2⟩
end RecursiveCalls
