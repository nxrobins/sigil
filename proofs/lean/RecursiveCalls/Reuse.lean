import RecursiveCalls.Closure

namespace RecursiveCalls
open Codec.Air
open DirectCalls

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

structure Saved where
  roots : List Nat
  entries : List (Nat × Option Definition × Option (List Nat))
deriving DecidableEq, Repr

def capture (g : Graph) (r : Ranks) (roots : List Nat) : Saved :=
  ⟨roots,(dependencies g roots).map fun i => (i,g[i]?,r[i]?)⟩

def matchesGroup (u : Graph) (s : Ranks) (newRoots : List Nat) (saved : Saved) :=
  decide (u.length ≤ 256 ∧ saved = capture u s newRoots)

def Stable (g u : Graph) (r s : Ranks) (roots : List Nat) :=
  ∀ i, Reaches g roots i → g[i]? = u[i]? ∧ r[i]? = s[i]?

theorem entry {g : Graph} (size : g.length ≤ 256) {r roots i d ks} :
    (i,d,ks) ∈ (capture g r roots).entries ↔
      Reaches g roots i ∧ g[i]? = d ∧ r[i]? = ks := by
  simp only [capture,List.mem_map,reach size,Prod.mk.injEq]
  constructor
  · rintro ⟨_,path,rfl,eq⟩
    exact ⟨path,eq⟩
  exact fun h => ⟨i,h.1,rfl,h.2⟩

theorem match_iff {g : Graph} (size : g.length ≤ 256) {r roots u s ys} :
    matchesGroup u s ys (capture g r roots) = true ↔
      u.length ≤ 256 ∧ roots = ys ∧ Stable g u r s roots := by
  simp only [matchesGroup,decide_eq_true_eq]
  constructor
  · rintro ⟨bounded,same⟩
    refine ⟨bounded,congrArg Saved.roots same,fun i path => ?_⟩
    have old := (entry size (r := r)).mpr ⟨path,rfl,rfl⟩
    rw [same] at old
    obtain ⟨_,d,ks⟩ := (entry bounded).mp old
    exact ⟨d.symm,ks.symm⟩
  rintro ⟨bounded,rfl,unchanged⟩
  have eq : Unchanged g u roots := fun i h => (unchanged i h).1
  have identical : dependencies g roots = dependencies u roots :=
    same_walk eq _ _ _ fun _ h => .initial (List.mem_eraseDups.mp h)
  refine ⟨bounded,?_⟩
  unfold capture
  rw [←identical]
  congr 1
  apply List.map_congr_left
  intro i mem
  obtain ⟨d,ks⟩ := unchanged i ((reach size).mp mem)
  rw [d,ks]

-- No cached result is executed. Rechecking the new group and matching
-- a dependency snapshot suffices even for refusal and out-of-domain calls.
theorem replace_group {g r u s roots ys} (before : certify g r = true)
    (after : certify u s = true) (accepted : matchesGroup u s ys (capture g r roots) = true)
    {i} (path : Reaches g roots i) :
    executeGroup g 4096 i = executeGroup u 4096 i := by
  have bound : g.length ≤ 256 := (of_decide_eq_true (Bool.and_eq_true_iff.mp before).1).2.1
  have eq := (((match_iff bound).mp accepted).2.2 i path).1
  funext x ledger
  have lookupEq : lookup g i x = lookup u i x := by rw [lookup,lookup,eq]
  cases row : lookup g i x with
  | none => rw [invalid row,invalid (lookupEq.symm.trans row)]
  | some a => rw [realizes before _ _ _ row,realizes after _ _ _ (lookupEq.symm.trans row)]
end RecursiveCalls
