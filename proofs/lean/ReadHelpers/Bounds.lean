import ReadHelpers.Flow

namespace ReadHelpers
variable {α σ} {p : Program α} {step : α → σ → Option (Bool × σ)} {k : Nat}
  {loc : Location} {stack : List Location} {s : σ} {rev : Trace} {o : Done σ}

theorem within (e : drive p step k loc stack s rev = some o) :
    rev.length < o.blocks.length ∧ o.blocks.length ≤ rev.length + k := by
  induction k generalizing loc stack s rev with
  | zero => cases e
  | succ k ih =>
    rw [drive] at e
    split at e
    · have h := ih e
      simp only [List.length_cons] at h
      omega
    · cases e
      simp
    · contradiction

theorem resize (e : drive p step k loc stack s rev = some o) (n : Nat)
    (enough : o.blocks.length ≤ rev.length + n) :
    drive p step n loc stack s rev = some o := by
  induction k generalizing loc stack s rev n with
  | zero => cases e
  | succ k ih =>
    have lt := (within e).1
    cases n with
    | zero => omega
    | succ n =>
      rw [drive] at e ⊢
      split at e
      · exact ih e n (by simp; omega)
      · exact e
      · exact e

theorem exact_steps (e : start p step s k = some o) (n : Nat) :
    start p step s n = if o.blocks.length ≤ n then some o else none := by
  split
  next ok => exact resize e n (by simpa)
  next short =>
    cases h : start p step s n with
    | none => rfl
    | some r =>
      have le : r.blocks.length ≤ n := by simpa using (within h).2
      have h' : start p step s k = some r := resize h k (by
        have := (within e).2
        simp only [List.length_nil,Nat.zero_add] at *
        omega)
      rw [e] at h'
      cases h'
      contradiction

end ReadHelpers
