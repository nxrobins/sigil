import ActorTransfer.Schedule

namespace ActorTransfer

def pumps : List Cmd → Nat
  | [] => 0
  | .submit .. :: cs => pumps cs
  | .pump :: cs => pumps cs + 1

theorem rank_bound {s : Service} (ok : sound s) {front : List Job}
    (waiting : front <+: s.queue) {cs : List Cmd} (service : front.length ≤ pumps cs) :
    front <+: (run s cs).2.flatMap Event.remove := by
  induction cs generalizing s front with
  | nil =>
    have empty := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero service)
    simp [empty]
  | cons a cs ih =>
    cases a with
    | submit d h bs =>
      have valid := after ok (.submit d h bs)
      have none : (offer s d h bs).2.remove = [] := by
        unfold offer
        split
        · rfl
        split <;> rfl
      have q := valid.2.1
      simp only [next,none,List.nil_append] at q
      have waits : front <+: (offer s d h bs).1.queue := by
        rw [← q]
        exact waiting.trans ⟨_,rfl⟩
      simpa [run,next,none] using ih valid.1 waits service
    | pump =>
      cases front with
      | nil => simp
      | cons j front =>
        obtain ⟨tail,eq⟩ := waiting
        have q : s.queue = j :: (front ++ tail) := eq.symm
        obtain ⟨valid,queue,_,pop,_⟩ := deliver_ok (shorter ok q) j
        have waits : front <+: (deliver {s with queue := front ++ tail} j).1.queue := by
          rw [queue];exact ⟨tail,rfl⟩
        simp only [List.length_cons,pumps] at service
        obtain ⟨suffix,done⟩ := ih valid waits (by omega)
        refine ⟨suffix,?_⟩
        simp only [run,next,q,List.flatMap_cons,pop,List.cons_append,List.nil_append]
        exact congrArg (List.cons j) done

/-- The token reference cannot be replayed as a transfer by
    the worker. Every reset reuses the existing retention slot. -/
theorem no_amplification (cs : List Cmd) :
    let s := (run (install readyHost) cs).1
    Conserved 192 s.ledger ∧ s.ledger.retained = some 1 ∧ s.ledger.moved = true ∧
      (∀ id, give s.ledger id = none ∧ splitOff s.ledger id = none) ∧
      s.parent = 185 ∧ s.balance ≤ 5 ∧ s.restarts ≤ 2 := by
  have ok := (history born cs).1
  simp only [ok.1]
  exact ⟨unique_move.1,rfl,rfl,unique_move.2,ok.2.1,ok.2.2.2.1,ok.2.2.2.2.1⟩

theorem serial_prefix {xs cs : List Cmd} (cut : xs <+: cs) :
    let p := run (install readyHost) xs
    sound p.1 ∧ p.2 <+: (run (install readyHost) cs).2 ∧
    [deferred] ++ p.2.flatMap Event.add = p.2.flatMap Event.remove ++ p.1.queue ∧
    p.1.restarts = (p.2.map Event.reset).sum ∧ (p.2.map Event.reset).sum ≤ 2 := by
  obtain ⟨valid,q,total,_⟩ := history born xs
  have z : (install readyHost).restarts = 0 := rfl
  rw [z,Nat.zero_add] at total
  refine ⟨valid,?_,q,total,total ▸ valid.2.2.2.2.1⟩
  obtain ⟨ys,rfl⟩ := cut
  rw [append_run]
  exact ⟨_,rfl⟩

end ActorTransfer
