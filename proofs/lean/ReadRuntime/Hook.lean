import ReadRuntime.Mediation

namespace ReadRuntime
open CsvRead

def denial := [("fs_read",(-403:Int),(0:Nat))]

def deniedAt (h : Host) (r : Request) : Prop :=
  ∃ s o, reached h r s o ∧ r.allows o.path = false

theorem other (h r s o t) :
    hooks (transferRun h r s o t).exit.journal = [] := by
  cases t with
  | unopened | interrupted => rfl
  | complete a xs =>
    simp only [transferRun]
    split
    · rfl
    · simp only [emit,hooks_append,no_hook]
      rfl

theorem hook_iff (h r) :
    let j := (path h r).exit.journal
    (hooks j = denial ↔ deniedAt h r) ∧
    (hooks j = [] ↔ ¬ deniedAt h r) := by
  by_cases no : deniedAt h r
  · obtain ⟨s,o,hit,blocked⟩ := no
    have has : deniedAt h r := ⟨s,o,hit,blocked⟩
    rw [at_grant hit,admitted,blocked]
    simp only [has,not_true_eq_false]
    exact ⟨iff_of_true rfl trivial,iff_of_false (by intro e; cases e) id⟩
  · suffices clear : hooks (path h r).exit.journal = [] by
      dsimp only
      simp [clear,no,denial]
    unfold path textOf
    split
    · rfl
    next bound =>
      cases txt : r.text with
      | none => rfl
      | some s =>
        simp only [summary]
        cases found : h.lookup s with
        | none => rfl
        | some o =>
          have granted : r.allows o.path = true := by
            cases deny : r.allows o.path
            · exact False.elim (
                no ⟨s,o,⟨Nat.le_of_not_lt bound,txt,found⟩,deny⟩)
            · rfl
          simp only [admitted,granted,if_true,other]

end ReadRuntime
