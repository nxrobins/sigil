import StreamLine.Invariant

namespace StreamLine

def Stable (p : Policy) (v : View) (c : Cursor) : State → Prop
  | .ready n t => Granted p ∧ Good p v t ∧ c = .idle n
  | .pending n t _ => Granted p ∧ Good p v t ∧ c = .asked n (request p t)
  | .held n r _ => Granted p ∧ Next p v r ∧ c = .posted n
  | .stop .ok => v.life = .closed ∧ Complete v
  | .stop _ => v.written <+: through v.received

variable {p : Policy} {v : View} {c : Cursor} {s u : State} {e : Event} {n : Nat}

theorem initial (p) : Stable p {} (.idle 0) (beginRun p) := by
  unfold beginRun
  split
  · exact ⟨by assumption,rfl,rfl⟩
  · exact List.prefix_rfl

theorem safe_output (h : Stable p v c s) : v.written <+: through v.received := by
  cases s with
  | ready | pending => exact output_prefix h.2.1
  | held => exact next_prefix h.2.1
  | stop r =>
    cases r with
    | ok => rw [h.2.1]; exact List.prefix_rfl
    | _ => exact h

theorem settled {r} (a : Granted p) (h : Next p v r) (cancel ok : Bool) :
    Stable p v (.idle (n+1)) (settle n r cancel ok) := by
  have z := next_prefix h
  cases cancel <;> cases ok
  · exact z
  · cases r with
    | none => exact h
    | some t => exact ⟨a,h,rfl⟩
  · exact z
  · exact z

theorem one (h : Stable p v c s) (take : step p s e = some u) :
    (SafeEvent p v e ∧ Ordered c e) ∧ Stable p (note v e) (move c e) u := by
  have pref := safe_output h
  cases s with
  | stop o => cases e <;> contradiction
  | ready n t =>
    obtain ⟨a,g,rfl⟩ := h
    cases e with
    | ask k op =>
      simp [step] at take
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := take
      exact ⟨⟨allowed a g,rfl⟩,a,g,rfl⟩
    | cancel =>
      cases take
      exact ⟨⟨trivial,trivial⟩,pref⟩
    | _ => contradiction
  | pending n t cancel =>
    obtain ⟨a,g,rfl⟩ := h
    cases e with
    | ask => cases cancel <;> contradiction
    | commit k op xs =>
      simp [step] at take
      obtain ⟨⟨rfl,rfl,ok⟩,rfl⟩ := take
      exact ⟨⟨⟨allowed a g,transfer ok⟩,rfl,rfl⟩,a,progress a g ok,rfl⟩
    | reply k ok =>
      cases ok with
      | true => cases cancel <;> contradiction
      | false =>
        simp [step] at take
        obtain ⟨rfl,rfl⟩ := take
        exact ⟨⟨trivial,rfl⟩,by cases cancel <;> exact pref⟩
    | delay k =>
      simp [step] at take
      obtain ⟨rfl,rfl⟩ := take
      exact ⟨⟨trivial,rfl⟩,a,g,rfl⟩
    | cancel =>
      cases cancel with
      | true => contradiction
      | false => cases take; exact ⟨⟨trivial,trivial⟩,a,g,rfl⟩
  | held n r cancel =>
    obtain ⟨a,g,rfl⟩ := h
    cases e with
    | ask | commit => cases cancel <;> contradiction
    | reply k ok =>
      simp [step] at take
      obtain ⟨rfl,rfl⟩ := take
      exact ⟨⟨trivial,by cases ok <;> rfl⟩,settled a g cancel ok⟩
    | delay k =>
      simp [step] at take
      obtain ⟨rfl,rfl⟩ := take
      exact ⟨⟨trivial,rfl⟩,a,g,rfl⟩
    | cancel =>
      cases cancel with
      | true => contradiction
      | false => cases take; exact ⟨⟨trivial,trivial⟩,a,g,rfl⟩

theorem many {es} (h : Stable p v c s) (trace : run p s es = some u) :
    Stable p (es.foldl note v) (es.foldl move c) u := by
  induction es generalizing s v c with
  | nil => cases trace; exact h
  | cons e es ih =>
    rw [run] at trace
    cases m : step p s e with
    | none => rw [m] at trace; contradiction
    | some next =>
      rw [m] at trace
      exact ih (one h m).2 trace

theorem stable {es} (trace : replay p es = some u) :
    Stable p (view es) (cursor es) u :=
  many (initial p) trace

theorem split_run {a b} (trace : run p s (a ++ b) = some u) :
    ∃ mid, run p s a = some mid ∧ run p mid b = some u := by
  rw [join] at trace
  cases m : run p s a with
  | none => rw [m] at trace; contradiction
  | some mid => rw [m] at trace; exact ⟨mid,rfl,trace⟩

theorem secure {es} (h : replay p es = some u) : Secure p es := by
  intro a e b eq
  subst es
  obtain ⟨mid,pre,rest⟩ := split_run h
  rw [run] at rest
  cases m : step p mid e with
  | none => rw [m] at rest; contradiction
  | some _ => exact (one (stable pre) m).1

theorem every_cut {es a} (h : replay p es = some u) (cut : a <+: es) :
    SoundPrefix p a := by
  obtain ⟨b,rfl⟩ := cut
  obtain ⟨_,pre,_⟩ := split_run h
  exact ⟨secure pre,safe_output (stable pre)⟩

theorem success {es} (h : replay p es = some (.stop .ok)) : Success es :=
  stable h

end StreamLine
