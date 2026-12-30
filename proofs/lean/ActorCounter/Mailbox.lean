import ActorCounter.Dispatch

namespace ActorCounter

inductive Command where
  | enqueue (m : Msg)
  | pump
  deriving DecidableEq, Repr

inductive Event where
  | unknown | full | accepted (m : Msg)
  | idle | popped (m : Msg) (out : Delivery)
  deriving DecidableEq, Repr

def offer (s : State) (m : Msg) : State × Event :=
  if m.receiver ≠ 1 then (s,.unknown) else
  if s.queue.length ≥ capacity then (s,.full) else
  ({s with queue := s.queue ++ [m]},.accepted m)

def transition (s : State) : Command → State × Event
  | .enqueue m => offer s m
  | .pump =>
    match s.queue with
    | [] => (s,.idle)
    | m :: tail =>
      let (t,r) := dispatch {s with queue := tail} m
      (t,.popped m r)

/-- Concrete counterpart of one host call to enqueue or drain with limit one. -/
def host (s : State) : Command → Option (State × Event)
  | .enqueue m => some (offer s m)
  | .pump =>
    match s.queue with
    | [] => some (s,.idle)
    | m :: tail => do
      let (t,r) ← invoke {s with queue := tail} m
      return (t,.popped m r)

def Event.added : Event → List Msg
  | .accepted m => [m]
  | _ => []

def Event.removed : Event → List Msg
  | .popped m _ => [m]
  | _ => []

def Event.ticks : Event → Nat
  | .popped m (.guest r) =>
    match parse m.payload with
    | some (_,y) => if r = .stale then 0 else signedSteps y
    | none => 0
  | _ => 0

def Event.commits (b : Nat) (e : Event) : Nat := min (Event.ticks e) b

variable {s t : State} {b} {a : Command} {e : Event}

theorem installed (b) : Valid (initial b) b := by
  simp [Valid,initial,capacity,modulus]

theorem refused (m : Msg) :
    (m.receiver ≠ 1 → offer s m = (s,.unknown)) ∧
    (m.receiver = 1 → capacity ≤ s.queue.length → offer s m = (s,.full)) ∧
    ((offer s m).2 = .accepted m ↔ m.receiver = 1 ∧ s.queue.length < capacity) := by
  unfold offer
  split <;> simp_all
  split <;> simp_all

theorem dequeue (good : Valid s b) {m tail} (q : s.queue = m :: tail) :
    m.receiver = 1 ∧ Valid {s with queue := tail} b := by
  obtain ⟨auth,c,f,size,members⟩ := good
  rw [q,List.length_cons] at size
  rw [q,List.forall_mem_cons] at members
  exact ⟨members.1,auth,c,f,Nat.le_of_succ_le size,members.2⟩

theorem simulation (good : Valid s b) (a : Command) :
    host s a = some (transition s a) := by
  cases a with
  | enqueue => rfl
  | pump =>
    cases q : s.queue with
    | nil => simp [host,transition,q]
    | cons m tail =>
      simp [host,transition,q,actual (dequeue good q).2.2.1]

theorem preserve (good : Valid s b) (h : transition s a = (t,e)) :
    Valid t b ∧ s.queue ++ e.added = e.removed ++ t.queue ∧
      (∀ m ∈ e.removed, m.receiver = 1) := by
  cases a with
  | enqueue m =>
    simp only [transition,offer] at h
    split at h
    · cases h; exact ⟨good,by simp [Event.added,Event.removed],by simp [Event.removed]⟩
    next target =>
      split at h
      · cases h; exact ⟨good,by simp [Event.added,Event.removed],by simp [Event.removed]⟩
      next space =>
        cases h
        obtain ⟨auth,c,f,_,members⟩ := good
        refine ⟨⟨auth,c,f,?_,?_⟩,rfl,by simp [Event.removed]⟩
        · simp only [List.length_append,List.length_singleton];omega
        intro k hk
        simp at hk
        rcases hk with old | rfl
        · exact members k old
        simpa using target
  | pump =>
    simp only [transition] at h
    split at h
    · cases h; exact ⟨good,by simp [Event.added,Event.removed],by simp [Event.removed]⟩
    next m tail q =>
      obtain ⟨who,rest⟩ := dequeue good q
      have z := authorized rest m
      cases h
      exact ⟨z.1,by simp [Event.added,Event.removed,q,z.2],by simp [Event.removed,who]⟩

end ActorCounter
