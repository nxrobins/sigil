import HttpWatch.Isolation
import HttpWatch.Receiver

namespace HttpWatch

structure State where
  pool : Pool
  worker : List Task := []
  rx : Rx := .starting
  deriving DecidableEq, Repr

/-- Atomic events are linearization points. A post reports whether
    the receiver end was still connected, independent of eventual use. -/
inductive Event where
  | other (op : Op)
  | worker (task : Task) (sent : Option Bool)
  | caller (a : Input)
  deriving DecidableEq, Repr

def posted (r : Rx) (t : Task) :=
  (message t).map fun _ => r.reply.isNone

def moveGuard (p : Pool) (i : Nat) (t : Task) :=
  if t = .dropGuard then p.step (.release i) else some p

def State.advance (s : State) (j : Job) (i : Nat) : Event → Option State
  | .other op => do
    guard (op.id ≠ i)
    return { s with pool := ← s.pool.step op }
  | .worker t sent => do
    let log := s.worker ++ [t]
    guard (log <+: j.script ∧ sent = posted s.rx t)
    let p ← moveGuard s.pool i t
    return { s with pool := p, worker := log }
  | .caller a => do
    let r ← s.rx.take (s.worker.filterMap message) (s.worker.contains .dropSender) a
    return { s with rx := r }

def State.phase (s : State) := if Task.dropGuard ∈ s.worker then Phase.spent else .live

def State.Valid (s : State) (j : Job) (i : Nat) : Prop :=
  s.pool.Safe ∧ s.pool.slots[i]? = some s.phase ∧ s.worker <+: j.script ∧
  s.rx.consumed <+: s.worker.filterMap message

def replay (j : Job) (i : Nat) : State → List Event → Option State
  | s,[] => some s
  | s,a::xs => (s.advance j i a).bind fun u => replay j i u xs

theorem first_state {i p q} (safe : Pool.Safe p) (ok : p.step (.spawn i) = some q) (j) :
    State.Valid ⟨q,[],.starting⟩ j i :=
  ⟨balance safe ok,(lifecycle ok rfl).2.1,List.nil_prefix,List.nil_prefix⟩

theorem next_state {s u j i e} (valid : State.Valid s j i) (ok : s.advance j i e = some u) :
    u.Valid j i := by
  obtain ⟨safe,token,part,prior⟩ := valid
  cases e with
  | other op =>
    simp [State.advance,Option.bind_eq_bind,Option.bind_eq_some_iff,guard] at ok
    obtain ⟨other,p,h,rfl⟩ := ok
    exact ⟨balance safe h,(no_change h other).trans token,part,prior⟩
  | caller a =>
    simp [State.advance,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨r,h,rfl⟩ := ok
    exact ⟨safe,token,part,fifo prior h⟩
  | worker t sent =>
    simp [State.advance,Option.bind_eq_bind,Option.bind_eq_some_iff,guard] at ok
    obtain ⟨⟨sub,_⟩,p,h,rfl⟩ := ok
    unfold moveGuard at h
    refine ⟨?_,?_,sub,prior.trans (sub_map message (List.prefix_append ..))⟩
    · split at h
      · exact balance safe h
      · cases h; exact safe
    · split at h
      · rename_i g
        have a := (lifecycle h rfl).2.1
        simpa [State.phase,g,Op.id] using a
      · rename_i ne
        cases h
        simpa [State.phase,Ne.symm ne] using token

theorem invariant {s u j i xs} (valid : State.Valid s j i) (ok : replay j i s xs = some u) :
    u.Valid j i := by
  induction xs generalizing s with
  | nil => cases ok;exact valid
  | cons e xs ih =>
    obtain ⟨t,h,tail⟩ := Option.bind_eq_some_iff.mp ok
    exact ih (next_state valid h) tail

theorem cut {s u j i xs ys} (valid : State.Valid s j i) (ok : replay j i s (xs ++ ys) = some u) :
    ∃ v, replay j i s xs = some v ∧ v.Valid j i ∧ replay j i v ys = some u := by
  induction xs generalizing s with
  | nil => exact ⟨s,rfl,valid,ok⟩
  | cons e xs ih =>
    obtain ⟨t,h,tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨v,hv,safe,rest⟩ := ih (next_state valid h) tail
    exact ⟨v,Option.bind_eq_some_iff.mpr ⟨t,h,hv⟩,safe,rest⟩

theorem decided {s u j i e} (stop : (State.rx s).reason ≠ none)
    (ok : s.advance j i e = some u) :
    u.rx.reason = s.rx.reason ∧ u.rx.consumed = s.rx.consumed := by
  cases e <;> simp [State.advance,Option.bind_eq_bind,Option.bind_eq_some_iff,guard] at ok
  · obtain ⟨_,_,_,rfl⟩ := ok;exact ⟨rfl,rfl⟩
  · obtain ⟨_,_,_,rfl⟩ := ok;exact ⟨rfl,rfl⟩
  · obtain ⟨_,h,rfl⟩ := ok;exact (no_more stop h).2

theorem immutable {s u j i xs a} (sent : (State.rx s).reply = some a)
    (ok : replay j i s xs = some u) : u.rx = s.rx := by
  induction xs generalizing s with
  | nil => cases ok; rfl
  | cons e xs ih =>
    obtain ⟨t,h,tail⟩ := Option.bind_eq_some_iff.mp ok
    have eq : t.rx = s.rx := by
      cases e <;> simp [State.advance,Option.bind_eq_bind,Option.bind_eq_some_iff,guard] at h
      · obtain ⟨_,_,_,rfl⟩ := h;rfl
      · obtain ⟨_,_,_,rfl⟩ := h;rfl
      · obtain ⟨_,k,rfl⟩ := h; exact False.elim (stable sent k)
    exact (ih (by rw [eq]; exact sent) tail).trans eq

end HttpWatch
