import DigestHost.Listing

namespace DigestHost.Listing
open KeyValue (Resource)

/-- A private projection of completed block actions. The snapshot and
    digest are proof inputs, never raw arguments to the diagnostic sink. -/
def atBlock (c : Call) (r : Resource) (p : Path) : PC → List Event
  | .dispatch 0 => [.request c.k c.arg]
  | .wrapper 0 => [.trace (.entryNotRequired c.k.name)]
  | .runner 0 => [.exports c.input.exports]
  | .inner 4 => match p with | .accepted xs => [.snapshot xs] | _ => []
  | .inner 7 => match p with | .accepted xs => [.compute c.k (digest c.k xs)] | _ => []
  | .output 1 => match p with | .accepted xs => [.store (transfer c r xs)] | _ => []
  | .output 8 => [.trace (done c)]
  | .dispatch 2 => [.reply (result c r p).value]
  | _ => []

def program (c r p) := linear (frames (stop c r p))

theorem projection (c r p) :
    (program c r p).flatMap (atBlock c r p) = history c r p := by
  cases p with
  | exports | invalid => rfl
  | accepted xs =>
    simp only [program,stop,history,pre,effects]
    split <;> rfl

theorem last (c r p) : ∃ past, program c r p = past ++ [.dispatch 2] ∧
    PC.dispatch 2 ∉ past := by
  unfold program
  generalize stop c r p = s
  refine ⟨(linear (frames s)).dropLast,?_⟩
  cases s <;> decide

theorem waiting {c r p pcs} (cut : pcs <+: program c r p) (partialRun : pcs ≠ program c r p) :
    (pcs.flatMap (atBlock c r p)) <+: pre c r p := by
  obtain ⟨past,eq,_⟩ := last c r p
  have full := projection c r p
  rw [eq,List.flatMap_append,history] at full
  have before : past.flatMap (atBlock c r p) = pre c r p := List.append_cancel_right full
  have size := Nat.lt_of_le_of_ne cut.length_le (mt cut.eq_of_length partialRun)
  rw [eq,List.length_append,List.length_singleton] at size
  rw [← before]
  have init : past <+: program c r p := eq.symm ▸ List.prefix_append _ _
  have short : pcs <+: past := by
    rcases List.prefix_or_prefix_of_prefix cut init with h|h
    · exact h
    · rw [h.eq_of_length_le (by omega)]; exact List.prefix_refl _
  obtain ⟨more,h⟩ := short
  rw [← h,List.flatMap_append]
  exact List.prefix_append _ _

theorem no_reply (c r p v) : Event.reply v ∉ pre c r p := by
  cases p <;> simp [pre,effects]

theorem pending {c r p pcs} (cut : pcs <+: program c r p) (partialRun : pcs ≠ program c r p)
    (v) : Event.reply v ∉ pcs.flatMap (atBlock c r p) :=
  fun hit => no_reply _ _ _ _ ((waiting cut partialRun).subset hit)

end DigestHost.Listing
