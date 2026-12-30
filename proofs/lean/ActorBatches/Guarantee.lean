import ActorBatches.Check

namespace ActorBatches
open ActorTransfer
open ActorCounter (modulus)

def Invariant (r : Evidence) :=
  sound r.final ∧ Conserved 192 r.final.ledger ∧
  (∀ id, give r.final.ledger id = none ∧ splitOff r.final.ledger id = none) ∧
  [deferred] ++ (tickets r.receipts).map Ticket.job = attempts r.receipts ++ r.final.queue ∧
  r.final.restarts = ((traceOf r.receipts).map Event.reset).sum ∧
  (∀ id, ((stream ((tickets r.receipts).map Call.post) id).map Ticket.ordinal).Nodup) ∧
  Covers r.log (opening ++ (traceOf r.receipts).filterMap notice) ∧
  r.log.lost + r.log.retained.length < modulus

theorem invariant {s p xs r} (ok : accepts s p xs r = true) : Invariant r := by
  have h := refinement ok
  obtain ⟨eq,⟨fit,clients,_⟩,rfl⟩ := checked.mp ok
  have a : s = Witness.installed := eq.trans Witness.linked.symm
  rw [a] at h
  obtain ⟨_,_,v,c,no,_,n,b⟩ := Witness.guarantee h
  exact ⟨v,c,no,projected born fit,n,once born fit clients,
    by simp only [predicted,recordOf,log_exact];exact retention _,b⟩

theorem schedule_prefix {s p xs r} (ok : accepts s p xs r = true) {ys} (cut : ys <+: xs) :
    let part := predicted p ys
    accepts s p ys part = true ∧ part.receipts <+: r.receipts ∧
      script part.receipts <+: script r.receipts ∧ Invariant part := by
  obtain ⟨subject,legal,rfl⟩ := checked.mp ok
  have more := (inside born cut).1
  have hit : accepts s p ys (predicted p ys) = true := checked.mpr ⟨subject,limits legal cut,rfl⟩
  refine ⟨hit,?_,more,invariant hit⟩
  obtain ⟨tail,rfl⟩ := cut
  simp only [predicted,recordOf,result,append_history]
  exact ⟨_,rfl⟩

/-- A cut may be internal to an unfinished drain. There is then no
    API reply for the interrupted batch in the single-attempt trace. -/
theorem interior {s p xs r} (ok : accepts s p xs r = true) {cs}
    (cut : cs <+: script r.receipts) :
    ∃ w, check s cs w = true ∧ w.events <+: traceOf r.receipts ∧
      sound w.final ∧ Conserved 192 w.final.ledger ∧
      [deferred] ++ w.events.flatMap Event.add = w.events.flatMap Event.remove ++ w.final.queue ∧
      w.final.restarts = (w.events.map Event.reset).sum ∧
      w.log.lost + w.log.retained.length < modulus := by
  obtain ⟨w,yes,pre,_,v,c,q,n,_,b⟩ := all_cuts (refinement ok) cut
  exact ⟨w,yes,pre,v,c,q,n,b⟩

theorem executable {s p xs r} (ok : accepts s p xs r = true) :
    s = Witness.installed ∧ actual xs = some (r.final,r.receipts) ∧
    ActorTransfer.actual (script r.receipts) = some (lower r) := by
  have h := (sound_check.mp (refinement ok)).2.2
  obtain ⟨subject,legal,rfl⟩ := checked.mp ok
  exact ⟨subject.trans Witness.linked.symm,actual_exact legal.1,h⟩

theorem response_bound {s p xs r} (ok : accepts s p xs r = true)
    {before later} (eq : xs = before ++ later) {front}
    (waiting : front <+: (result before).1.queue) (service : front.length ≤ opportunities later) :
    front <+: attempts (r.receipts.drop before.length) := by
  obtain ⟨_,_,rfl⟩ := checked.mp ok
  subst xs
  have h := compose born before
  have len := congrArg List.length h.2.1
  rw [List.length_map] at len
  simp only [predicted,recordOf,result,origin,append_history]
  rw [List.drop_left' len]
  exact sufficient h.2.2 waiting service

end ActorBatches
