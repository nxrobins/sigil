import SolverHost.Listing

namespace SolverHost.Listing

def atBlock (c : Call) (r : Route) : PC → List Event
  | .entry 0 => [.request c.arg]
  | .auth 1 => [.authority (r != .denied)]
  | .entry 5 => [deny]
  | .entry 3 => [.length c.arg.len]
  | .entry 11 => [.exports (r != .exports)]
  | .entry 15 => [.attemptRead c.arg]
  | .text 0 => match r with
    | .badText xs | .nul xs | .solve xs _ => [.snapshot xs]
    | _ => []
  | .text 2 => [.decode (!(stop r == .badText))]
  | .entry 21 => [.interiorNul (stop r == .nul)]
  | .core 0 => [.new .config]
  | .core 1 => [.new .context]
  | .core 2 => [.new .solver]
  | .core 3 => [.new .params]
  | .core 4 => [.setLimit limit]
  | .core 5 => [.install]
  | .core 6 => match r with | .solve xs _ => [.parse xs] | _ => []
  | .core 8 => [.assertions (stop r != .solve .empty)]
  | .core 13 => match r with | .solve _ o => [.check o] | _ => []
  | .core 19 | .core 23 => [.release .params]
  | .core 20 | .core 24 => [.release .solver]
  | .core 21 | .core 25 => [.release .context]
  | .core 22 | .core 26 => [.release .config]
  | .entry 32 => [.reply r.code]
  | _ => []

def program (r) := linear (frames (stop r))

theorem projection (c r) : (program r).flatMap (atBlock c r) = history c r := by
  cases r with
  | solve xs o => cases o <;> rfl
  | _ => rfl

theorem last (r) : ∃ past, program r = past ++ [.entry 32] ∧ PC.entry 32 ∉ past := by
  unfold program
  generalize stop r = s
  refine ⟨(linear (frames s)).dropLast,?_⟩
  cases s <;> try decide
  rename_i o; cases o <;> decide

theorem waiting {c r pcs} (cut : pcs <+: program r) (partialRun : pcs ≠ program r) :
    (pcs.flatMap (atBlock c r)) <+: before c r := by
  obtain ⟨past,eq,_⟩ := last r
  have full := projection c r
  rw [eq,List.flatMap_append,history] at full
  have before : past.flatMap (atBlock c r) = before c r := List.append_cancel_right full
  have size := Nat.lt_of_le_of_ne cut.length_le (mt cut.eq_of_length partialRun)
  rw [eq,List.length_append,List.length_singleton] at size
  rw [← before]
  have init : past <+: program r := eq.symm ▸ List.prefix_append _ _
  have short : pcs <+: past := by
    rcases List.prefix_or_prefix_of_prefix cut init with h|h
    · exact h
    · rw [h.eq_of_length_le (by omega)]; exact List.prefix_refl _
  obtain ⟨more,h⟩ := short
  rw [← h,List.flatMap_append]
  exact List.prefix_append _ _

theorem no_reply (c r v) : Event.reply v ∉ before c r := by
  cases r <;> try simp [before,localEvents,deny]
  rename_i xs o; cases o <;> simp [backend]

theorem pending {c r pcs} (cut : pcs <+: program r) (partialRun : pcs ≠ program r)
    (v) : Event.reply v ∉ pcs.flatMap (atBlock c r) :=
  fun hit => no_reply _ _ _ ((waiting cut partialRun).subset hit)

end SolverHost.Listing
