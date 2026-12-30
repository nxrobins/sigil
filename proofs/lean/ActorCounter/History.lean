import ActorCounter.Mailbox

namespace ActorCounter

variable {s t : State} {b} {a : Command} {e : Event}

theorem count_dispatch (good : Valid s b) (m : Msg) :
    (dispatch s m).1.count = advance s.count ((Event.popped m (dispatch s m).2).commits b) := by
  have no : advance s.count 0 = s.count := by
    simp [advance,Nat.mod_eq_of_lt good.2.1]
  have auth : s.auth.units = b := by rw [good.1];rfl
  unfold dispatch
  split
  · simp [Event.commits,Event.ticks,no]
  cases h : parse m.payload with
  | none => simp [Event.commits,Event.ticks,no]
  | some p =>
    obtain ⟨x,y⟩ := p
    by_cases same : s.count = x
    · subst x
      by_cases paid : signedSteps y < b <;>
        simp [commit,contract,finish,auth,Event.commits,Event.ticks,h,paid]
    simp [commit,contract,same,Event.commits,Event.ticks,h,no]

theorem count_step (good : Valid s b) (stepOK : transition s a = (t,e)) :
    t.count = advance s.count (e.commits b) := by
  have no : advance s.count 0 = s.count := by simp [advance,Nat.mod_eq_of_lt good.2.1]
  cases a with
  | enqueue m =>
    simp only [transition,offer] at stepOK
    split at stepOK
    · cases stepOK; simp [Event.commits,Event.ticks,no]
    split at stepOK <;> cases stepOK <;> simp [Event.commits,Event.ticks,no]
  | pump =>
    simp only [transition] at stepOK
    split at stepOK
    · cases stepOK; simp [Event.commits,Event.ticks,no]
    next m tail q =>
      cases stepOK
      exact count_dispatch (dequeue good q).2 m

def run (s : State) : List Command → State × List Event
  | [] => (s,[])
  | a :: tail =>
    let (t,e) := transition s a
    let (v,es) := run t tail
    (v,e::es)

def ticks (b : Nat) (es : List Event) := (es.map (Event.commits b)).sum

def Invariant (b : Nat) (s t : State) (es : List Event) :=
  Valid t b ∧ t.count = advance s.count (ticks b es) ∧
  s.queue ++ es.flatMap Event.added = es.flatMap Event.removed ++ t.queue ∧
  (∀ m ∈ es.flatMap Event.removed, m.receiver = 1)

theorem history (good : Valid s b) (cs : List Command) :
    Invariant b s (run s cs).1 (run s cs).2 := by
  induction cs generalizing s with
  | nil => simp [run,Invariant,good,ticks,advance,Nat.mod_eq_of_lt good.2.1]
  | cons a cs ih =>
    obtain ⟨t,e,stepOK⟩ := show ∃ t e, transition s a = (t,e) from ⟨_,_,rfl⟩
    obtain ⟨valid,queue,who⟩ := preserve good stepOK
    have update := count_step good stepOK
    obtain ⟨post,total,order,routed⟩ := ih valid
    simp only [Invariant,run,stepOK,List.flatMap_cons]
    refine ⟨post,?_,?_,?_⟩
    · rw [total,update,compose]
      simp [ticks]
    · rw [← List.append_assoc,queue,List.append_assoc,order,List.append_assoc]
    intro m hm
    rcases List.mem_append.mp hm with hs|hs
    · exact who m hs
    exact routed m hs

theorem run_append (s : State) (xs ys : List Command) :
    run s (xs ++ ys) =
      ((run (run s xs).1 ys).1, (run s xs).2 ++ (run (run s xs).1 ys).2) := by
  induction xs generalizing s with
  | nil => simp [run]
  | cons a xs ih => simp [run,ih]

/-- At every external cut, the complete list of successful offers is
    exactly the sequence of attempted deliveries followed by the backlog. -/
theorem every_prefix {cs xs : List Command} (cut : xs <+: cs) (b) :
    let done := run (initial b) xs
    Valid done.1 b ∧ done.1.count = ticks b done.2 % modulus ∧
      done.2.flatMap Event.added = done.2.flatMap Event.removed ++ done.1.queue ∧
      (∀ m ∈ done.2.flatMap Event.removed, m.receiver = 1) ∧
      done.2 <+: (run (initial b) cs).2 := by
  obtain ⟨ys,rfl⟩ := cut
  obtain ⟨post,total,order,routed⟩ := history (installed b) xs
  refine ⟨post,?_,order,routed,?_⟩
  · simpa [advance,initial] using total
  rw [run_append]
  exact ⟨_,rfl⟩

end ActorCounter
