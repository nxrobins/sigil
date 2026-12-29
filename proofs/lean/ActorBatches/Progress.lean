import ActorBatches.Replay

namespace ActorBatches
open ActorTransfer

/-- Count only positive service calls. A single failure can discard
    the entire unused portion of a requested drain limit. -/
def opportunities : List Call → Nat
  | [] => 0
  | .post _ :: xs => opportunities xs
  | .service 0 :: xs => opportunities xs
  | .service (_+1) :: xs => opportunities xs + 1

def attempts (rs : List Receipt) := (traceOf rs).flatMap Event.remove

theorem stays (s : Service) (t : Ticket) : s.queue <+: (turn s (.post t)).1.queue := by
  simp only [turn,next,packet,send,offer]
  split
  · exact List.prefix_refl _
  split
  · exact ⟨_,rfl⟩
  exact List.prefix_refl _

theorem no_post_delivery (s t) : (turn s (.post t)).2.trace.flatMap Event.remove = [] := by
  simp only [turn,next,packet,send,offer]
  split
  · rfl
  split <;> rfl

theorem sufficient {s} (ok : sound s) {front : List Job} (wait : front <+: s.queue)
    {xs} (h : front.length ≤ opportunities xs) :
    front <+: attempts (historyOf s xs).2 := by
  induction xs generalizing s front with
  | nil =>
    have e := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h)
    simp [e]
  | cons a xs ih =>
    have good := (linearize ok a).2.2
    simp only [historyOf,attempts,traceOf,List.flatMap_cons,List.flatMap_append]
    cases a with
    | post t =>
      rw [no_post_delivery,List.nil_append]
      exact ih good (wait.trans (stays s t)) h
    | service n =>
      cases n with
      | zero => exact ih ok wait h
      | succ n =>
        cases front with
        | nil => simp
        | cons j js =>
          have nonempty : s.queue ≠ [] := by
            obtain ⟨tail,e⟩ := wait
            rw [← e]
            simp
          have gt := positive ok nonempty (Nat.zero_lt_succ n)
          have u := batch_exact ok (n+1)
          let k := (batch s (n+1)).events.length
          change 0 < k at gt
          have remaining : (j::js).drop k <+: (batch s (n+1)).final.queue := by
            rw [u.pending]
            obtain ⟨tail,e⟩ := wait
            rw [← e]
            by_cases splitAt : (j::js).length ≤ k
            · rw [List.drop_eq_nil_of_le splitAt];simp
            rw [List.drop_append_of_le_length (by omega)]
            exact ⟨_,rfl⟩
          have enough : ((j::js).drop k).length ≤ opportunities xs := by
            rw [List.length_drop]
            simp only [opportunities] at h
            omega
          have later := ih good remaining enough
          simp only [turn,Receipt.trace,u.removed]
          by_cases small : (j::js).length ≤ k
          · have sub : (j::js) <+: s.queue.take k := by
              obtain ⟨tail,e⟩ := wait
              rw [← e,List.take_append,List.take_of_length_le small]
              exact ⟨_,rfl⟩
            exact sub.trans ⟨_,rfl⟩
          have eq : (j::js).take k = s.queue.take k := by
            obtain ⟨suf,eq⟩ := wait
            rw [← eq,List.take_append_of_le_length (by omega)]
          obtain ⟨rest,pfx⟩ := later
          refine ⟨rest,?_⟩
          rw [← List.take_append_drop k (j::js),List.append_assoc,eq,pfx]
          rfl

end ActorBatches
