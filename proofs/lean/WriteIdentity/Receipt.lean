import WriteIdentity.Ledger

namespace WriteIdentity
open FileWrite
open HostOperations (Package bound linked)

/-- Offline metadata. A token identifies this open for this one call.
    Offers, interrupts, errors, drops and replies all carry it. -/
structure Ticket where
  token : Nat
  event : Event
  deriving DecidableEq, Repr

def tag (h : Handle) (events : List Event) := events.map (Ticket.mk h.token)

def screen (b : Package) (f : System) (j : Job) (e : Observation) (xs : Bytes)
    (log : List Ticket) : Option (Destination × Handle × State) := do
  guard (HostOperations.bound b && decide (xs.length ≤ bodyCap))
  let .found d (.opened h) ← observe f j e | none
  guard (log.all fun t => t.token == h.token)
  let q ← run d.obj (next xs) (log.map Ticket.event)
  return (d,h,q)

variable {b : Package} {f : System} {j : Job} {e : Observation} {xs : Bytes}
  {d : Destination} {h : Handle} {log : List Ticket} {q : State}

theorem tags : (∀ t ∈ log, t.token = h.token) ↔ log = tag h (log.map Ticket.event) := by
  constructor
  · intro same
    induction log with
    | nil => rfl
    | cons t ts ih =>
      obtain ⟨k,x⟩ := t
      have eq : k = h.token := same ⟨k,x⟩ (by simp)
      subst k
      exact congrArg (List.cons _) (ih fun t mem => same t (List.mem_cons_of_mem _ mem))
  · intro eq t mem
    rw [eq] at mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    rfl

structure Admissible (b : Package) (f : System) (j : Job) (e : Observation)
    (xs : Bytes) (log : List Ticket) (d : Destination) (h : Handle) : Prop where
  package : HostOperations.Linked b
  size : xs.length ≤ bodyCap
  observation : observe f j e = some (.found d (.opened h))
  same : ∀ t ∈ log, t.token = h.token

theorem passes : screen b f j e xs log = some (d,h,q) ↔
    Admissible b f j e xs log d h ∧ run d.obj (next xs) (log.map Ticket.event) = some q := by
  constructor
  · intro yes
    simp only [screen,Option.bind_eq_bind,Option.bind_eq_some_iff,permit] at yes
    obtain ⟨_,gate,z,obs,rest⟩ := yes
    rw [Bool.and_eq_true,linked,decide_eq_true_eq] at gate
    cases z with
    | missing | noName => contradiction
    | found dst a =>
      cases a with
      | denied | loop | failed => contradiction
      | opened fd =>
        simp only [Option.bind_eq_some_iff] at rest
        obtain ⟨_,tokens,st,runs,eq⟩ := rest
        cases eq
        rw [permit,List.all_eq_true] at tokens
        simp only [beq_iff_eq] at tokens
        exact ⟨⟨gate.1,gate.2,obs,tokens⟩,runs⟩
  · rintro ⟨ok,runs⟩
    have yes : (log.all fun t => t.token == h.token) = true :=
      List.all_eq_true.mpr fun t mem => beq_iff_eq.mpr (ok.same t mem)
    simp only [screen,guard,linked.mpr ok.package,decide_eq_true ok.size,ok.observation,yes,
      runs,Bool.and_true,if_true,Option.bind_eq_bind,Option.bind_some]
    rfl

theorem possible :
    (∃ state, screen b f j e xs log = some (d,h,state)) ↔
    Admissible b f j e xs log d h ∧
      ∃ ts, log <+: tag h (serve d.obj xs ts).events := by
  constructor
  · rintro ⟨state,pass⟩
    obtain ⟨ok,runs⟩ := passes.mp pass
    obtain ⟨ts,sub⟩ := realize _ _ _ _ runs
    exact ⟨ok,ts,by rw [tags.mp ok.same]; exact sub.map _⟩
  · rintro ⟨ok,ts,part⟩
    have sub : log.map Ticket.event <+: (serve d.obj xs ts).events := by
      simpa [tag,List.map_map,Function.comp_def] using part.map Ticket.event
    obtain ⟨q,runs,_⟩ := FileWrite.cut (conforms _ _ _) sub
    exact ⟨q,passes.mpr ⟨ok,runs⟩⟩

theorem finished {status} : screen b f j e xs log = some (d,h,.stopped status) ↔
    Admissible b f j e xs log d h ∧
      ∃ ts, serve d.obj xs ts = ⟨log.map Ticket.event,status⟩ := by
  rw [passes,stopped_realizable]

theorem scope (pass : screen b f j e xs log = some (d,h,q)) :
    b = HostOperations.Witness.subject ∧ Held f d h ∧
    (∃ g, j.grant d = some g ∧ g ∈ j.writes ∧ g <+: d.path) ∧
    (∀ t ∈ log, t.token = h.token) ∧
    Account xs (writes (log.map Ticket.event)) q ∧
    (∀ s, ledger f.files (fragment s d (log.map Ticket.event)) =
      put f.files h.key (writes (log.map Ticket.event))) := by
  obtain ⟨ok,runs⟩ := passes.mp pass
  obtain ⟨s,wire,k,_,verified⟩ := found.mp ok.observation
  obtain ⟨hold,granted⟩ := opened verified
  refine ⟨(HostOperations.Witness.exact_package b).mp ok.package,hold,granted,
    ok.same,accounted runs,fun s => ?_⟩
  rw [account runs,hold.key]

end WriteIdentity
