import StreamLine.Link

namespace StreamLine

/-- Generate offers with the selected guest, never from a proposed answer.
    The only simulated host responses here are the progressing provider's.
    General traces, including errors and cancellation, use execute. -/
def serve (i : Image) (engine : Engine) (p : Policy) (schedule : Schedule) :
    Nat → Nat → Bytes → Task → Option (List Event)
  | 0,_,_,_ => some []
  | fuel+1,n,rest,t => do
    let xs := delivered p (schedule n) rest t
    let op := request p t
    let .held _ follow false ← guestStep i engine p (.pending n t false) (.commit n op xs)
      | none
    let more ← match follow with
      | none => some []
      | some u => serve i engine p schedule fuel (n+1) (remaining rest t xs) u
    return turn (schedule n) n op xs ++ more

def emit (i : Image) (engine : Engine) (p : Policy) (schedule : Schedule)
    (fuel : Nat) (source : Bytes) :=
  if checked i ∧ Granted p then serve i engine p schedule fuel 0 source .start else none

variable {i : Image} {p : Policy} {v : View} {t : Task} {es : List Event}
  {engine : Engine} {fuel : Nat} {source : Bytes} {schedule : Schedule}

theorem generated (h : checked i = true) (a : Granted p) (g : Good p v t)
    (engine schedule fuel n rest) :
    serve i engine p schedule fuel n rest t = some (drive p schedule fuel n rest t) := by
  induction fuel generalizing n t v rest with
  | zero => rfl
  | succ k ih =>
    have legalChunk := supplied g (schedule n) rest
    simp only [serve,drive,event_eq h a,step,legalChunk,and_self,if_true]
    cases next : advance t (delivered p (schedule n) rest t) with
    | none => rfl
    | some u =>
      have good := progress a g legalChunk
      rw [next] at good
      simp [ih good]

theorem emit_iff : emit i engine p schedule fuel source = some es ↔
    checked i = true ∧ Granted p ∧ es = session p schedule fuel source := by
  unfold emit
  split
  next h =>
    rw [generated h.1 h.2 (t := .start) (v := {}) rfl,session,if_pos h.2]
    simp [h.1,h.2,eq_comm]
  next h => simp; exact fun c a _ => h ⟨c,a⟩

theorem emission (h : checked i = true) (a : Granted p)
    (enough : 2 * source.length + 4 ≤ fuel) (engine schedule) :
    ∃ events, emit i engine p schedule fuel source = some events ∧
      acceptsOutput i engine p events (through source) = true ∧
      (view events).received <+: source ∧ requests events ≤ 2 * source.length + 4 := by
  exact ⟨_,emit_iff.mpr ⟨h,a,rfl⟩,must_accept h a schedule enough engine⟩

theorem budget_cut (run : emit i engine p schedule fuel source = some es) :
    (∃ s, execute i engine p es = some s) ∧ ∀ c, c <+: es → SoundPrefix p c := by
  obtain ⟨h,a,rfl⟩ := emit_iff.mp run
  rw [correspondence h]
  exact bounded_cut a schedule fuel source

theorem independent (h : checked i = true) {j : Image} (k : checked j = true)
    (engine other p schedule fuel source) :
    emit i engine p schedule fuel source = emit j other p schedule fuel source := by
  by_cases a : Granted p
  · exact (emit_iff.mpr ⟨h,a,rfl⟩).trans (emit_iff.mpr ⟨k,a,rfl⟩).symm
  · simp [emit,a]

theorem false_output {ys} (different : ys ≠ through (view es).received) :
    acceptsOutput i engine p es ys = false :=
  Bool.eq_false_iff.mpr fun h => different (accepted_output h).2.2.2.1

theorem premature {ys} (missing : 10 ∉ ys) (no : ¬ EndRead (view es)) :
    acceptsOutput i engine p es ys = false :=
  Bool.eq_false_iff.mpr fun h => no ((accepted_output h).2.2.2.2 missing)

theorem lost_write {ys} (loss : (view es).written ≠ ys) :
    acceptsOutput i engine p es ys = false :=
  Bool.eq_false_iff.mpr fun h => loss (of_decide_eq_true h).2

end StreamLine
