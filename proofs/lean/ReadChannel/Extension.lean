import ReadChannel.Machine
namespace ReadChannel
open CsvRead ReadProvider

variable {h : IO.Handle} {s t : IO.State} {e : IO.Record} {tail : Bytes}

theorem extend_nil (s : IO.State) : extend s [] = s := by simp [extend]

theorem future (ok : IO.step h s e = some t) (notEnd : e.2 ≠ IO.Op.bytes [] ∨ tail = []) :
    IO.step h (extend s tail) e = some (extend t tail) := by
  rcases notEnd with ne|rfl
  · rcases e with ⟨w,op⟩
    have eq := (IO.transition ok).1
    change w = h at eq
    subst w
    simp only [IO.step,if_true] at ok ⊢
    cases op with
    | bytes part =>
      cases part with
      | nil => exact False.elim (ne rfl)
      | cons x xs =>
        cases ph : s.phase <;> simp [IO.advance,ph] at ok
        next n =>
          obtain ⟨⟨bound,pre⟩,rfl⟩ := ok
          have kept := pre.trans (List.prefix_append s.rest tail)
          simp [IO.advance,extend,ph,bound,kept]
          exact List.drop_append_of_le_length (show xs.length + 1 ≤ s.rest.length from pre.length_le)
    | _ =>
      cases ph : s.phase <;> simp [IO.advance,ph] at ok
      all_goals first | subst t; simp [extend,IO.advance,ph]
                      | obtain ⟨bound,rfl⟩ := ok; simp [extend,IO.advance,ph,bound]
  simp only [extend_nil,ok]

end ReadChannel
