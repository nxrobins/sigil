import StreamLine.Execution

namespace StreamLine

variable {p : Policy} {s u : State} {e : Event} {es : List Event} {n : Nat}

def Cancelling : State → Prop
  | .pending _ _ true | .held _ _ true | .stop .cancelled => True
  | _ => False

def Settlement : Event → Prop
  | .delay _ | .commit .. | .reply .. => True
  | _ => False

theorem cancel_step (h : step p s .cancel = some u) : Cancelling u := by
  cases s with
  | ready => cases h; trivial
  | pending _ _ c | held _ _ c => cases c <;> first | contradiction | cases h; trivial
  | stop => contradiction

theorem settling (c : Cancelling s) (h : step p s e = some u) :
    Settlement e ∧ Cancelling u := by
  cases s with
  | stop => cases e <;> contradiction
  | ready => contradiction
  | pending n t cancelled =>
    cases cancelled with
    | false => contradiction
    | true =>
      cases e with
      | cancel | ask => contradiction
      | delay =>
        simp [step] at h
        obtain ⟨_,rfl⟩ := h; exact ⟨trivial,trivial⟩
      | commit =>
        simp [step] at h
        obtain ⟨_,rfl⟩ := h; exact ⟨trivial,trivial⟩
      | reply _ ok =>
        cases ok with
        | true => contradiction
        | false =>
          simp [step] at h
          obtain ⟨_,rfl⟩ := h; exact ⟨trivial,trivial⟩
  | held n r cancelled =>
    cases cancelled with
    | false => contradiction
    | true =>
      cases e with
      | cancel | ask | commit => contradiction
      | delay | reply =>
        simp [step] at h
        obtain ⟨_,rfl⟩ := h; exact ⟨trivial,trivial⟩

theorem settlement (c : Cancelling s) (h : run p s es = some u) :
    Cancelling u ∧ ∀ x ∈ es, Settlement x := by
  induction es generalizing s with
  | nil => cases h; exact ⟨c,by simp⟩
  | cons x xs ih =>
    rw [run] at h
    cases t : step p s x with
    | none => rw [t] at h; contradiction
    | some y =>
      rw [t] at h
      obtain ⟨here,next⟩ := settling c t
      obtain ⟨last,rest⟩ := ih next h
      exact ⟨last,fun e a => (List.mem_cons.mp a).elim (fun eq => eq.symm ▸ here) (rest e)⟩

theorem no_restart {before after}
    (h : replay p (before ++ .cancel :: after) = some u) :
    Cancelling u ∧ ∀ x ∈ after, Settlement x := by
  obtain ⟨s,_,rest⟩ := split_run h
  rw [run] at rest
  cases t : step p s .cancel with
  | none => rw [t] at rest; contradiction
  | some y => rw [t] at rest; exact settlement (cancel_step t) rest

theorem cancelled {before after result}
    (h : replay p (before ++ .cancel :: after) = some (.stop result)) :
    result = .cancelled := by
  have z := (no_restart h).1
  cases result <;> first | rfl | contradiction

theorem failure_event (h : step p s e = some (.stop (.failed n))) :
    e = .reply n false := by
  cases s with
  | ready => cases e <;> simp [step] at h
  | stop => cases e <;> contradiction
  | pending k t c =>
    cases e with
    | reply i ok =>
      cases c <;> cases ok <;> simp [step,settle] at h
      obtain ⟨rfl,rfl⟩ := h; rfl
    | _ => cases c <;> simp [step] at h
  | held k r c =>
    cases e with
    | reply i ok =>
      cases c <;> cases ok <;> cases r <;> simp [step,settle,resume] at h
      all_goals obtain ⟨rfl,rfl⟩ := h; rfl
    | _ => cases c <;> simp [step] at h

theorem failed (h : replay p es = some (.stop (.failed n))) :
    ∃ before, es = before ++ [.reply n false] := by
  rcases List.eq_nil_or_concat es with rfl | ⟨a,e,rfl⟩
  · unfold replay beginRun at h; split at h <;> simp [run] at h
  · rw [List.concat_eq_append] at h ⊢
    obtain ⟨_,_,last⟩ := split_run h
    simp [run] at last
    exact ⟨a,by rw [failure_event last]⟩

/-- Visible bytes are monotone even on cancellation and error paths. -/
theorem retained (a b : List Event) :
    (view a).received <+: (view (a ++ b)).received ∧
    (view a).written <+: (view (a ++ b)).written := by
  obtain ⟨r,rfl⟩ : ∃ r : List Event, b = r.reverse := ⟨b.reverse,by simp⟩
  induction r with
  | nil => simp
  | cons e b ih =>
    rw [List.reverse_cons,← List.append_assoc,view_snoc]
    cases e with
    | commit _ op xs =>
      cases op with
      | read => exact ⟨ih.1.trans (List.prefix_append _ xs),ih.2⟩
      | write => exact ⟨ih.1,ih.2.trans (List.prefix_append _ xs)⟩
      | _ => exact ih
    | _ => exact ih

end StreamLine
