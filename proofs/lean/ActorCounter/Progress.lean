import ActorCounter.History

namespace ActorCounter

def opportunities : List Command → Nat
  | [] => 0
  | .pump :: cs => 1 + opportunities cs
  | .enqueue _ :: cs => opportunities cs

/-- The caller continues pumping after any trap. No fairness of the host
    scheduler is assumed. Later sends cannot increase an existing rank. -/
theorem wait_bound {s : State} {b} (good : Valid s b) {front : List Msg}
    (waiting : front <+: s.queue) {cs : List Command}
    (enough : front.length ≤ opportunities cs) :
    front <+: (run s cs).2.flatMap Event.removed := by
  induction cs generalizing s front with
  | nil =>
    have empty : front = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero enough)
    simp [empty]
  | cons a cs ih =>
    cases a with
    | enqueue m =>
      have ok := preserve good (a:=.enqueue m) (t:=(offer s m).1) (e:=(offer s m).2) rfl
      have none : (offer s m).2.removed = [] := by
        unfold offer
        split
        · rfl
        split <;> rfl
      have after := ok.2.1
      rw [none,List.nil_append] at after
      have waits : front <+: (offer s m).1.queue := by
        rw [← after]
        exact waiting.trans ⟨_,rfl⟩
      simpa [run,transition,none] using ih ok.1 waits enough
    | pump =>
      cases front with
      | nil => simp
      | cons m front =>
        obtain ⟨rest,q⟩ := waiting
        have eq : s.queue = m :: (front ++ rest) := q.symm
        let cut := {s with queue := front ++ rest}
        have ok := authorized (dequeue good eq).2 m
        have waits : front <+: (dispatch cut m).1.queue := by
          unfold cut
          rw [ok.2];exact ⟨rest,rfl⟩
        simp only [opportunities,List.length_cons] at enough
        have restOK := ih ok.1 waits (by omega)
        obtain ⟨suffix,holds⟩ := restOK
        refine ⟨suffix,?_⟩
        simp only [run,transition,eq,List.flatMap_cons,Event.removed,List.cons_append,List.nil_append]
        exact congrArg (List.cons m) holds

theorem next_after_failure {s : State} {b : Nat} (good : Valid s b)
    {m n tail} (q : s.queue = m :: n :: tail) :
    let first := (transition s .pump).1
    first.queue = n :: tail ∧
    (transition first .pump).2 = .popped n (dispatch {first with queue := tail} n).2 := by
  have eq : (transition s .pump).1.queue = n :: tail := by
    simp only [transition,q]
    exact (authorized (dequeue good q).2 m).2
  refine ⟨eq,?_⟩
  generalize (transition s .pump).1 = t at eq ⊢
  simp only [transition,eq]

theorem no_extra_pop {s : State} {b} (good : Valid s b) (cs) :
    ((run s cs).2.flatMap Event.removed).length + (run s cs).1.queue.length =
    s.queue.length + ((run s cs).2.flatMap Event.added).length := by
  have order := (history good cs).2.2.1
  simpa using (congrArg List.length order.symm)

end ActorCounter
