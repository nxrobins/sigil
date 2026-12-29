import ActorBatches.Turn

namespace ActorBatches
open ActorTransfer

/-- Only the private replay uses this two-list queue. Normalize it
    when the front is empty, preserving the worker state across rotations. -/
structure Buffer where
  front : Service
  back : List Job
  deriving Repr, DecidableEq

def view (b : Buffer) : Service :=
  {b.front with queue := b.front.queue ++ b.back.reverse}

def flush (b : Buffer) : Buffer :=
  if b.front.queue.isEmpty then ⟨view b,[]⟩ else b

theorem rotate (b) :
    view (flush b) = view b ∧ ((flush b).front.queue = [] → (flush b).back = []) := by
  unfold flush
  split
  · simp [view]
  · next h => simp_all

def pump (b : Buffer) : Option (Buffer × Event) := do
  let q := flush b
  let (t,e) ← concrete q.front .pump
  return (⟨t,q.back⟩,e)

theorem portion {s : Service} {tail : List Job}
    (ok : sound {s with queue := s.queue ++ tail}) : sound s := by
  obtain ⟨a,b,c,d,e,len,all⟩ := ok
  simp only [List.length_append] at len
  exact ⟨a,b,c,d,e,by omega,fun j h => all j (List.mem_append_left _ h)⟩

def extend (s : Service) (suffix : List Job) := {s with queue := s.queue ++ suffix}

theorem carry (s : Service) (r : List Job) (nonempty : s.queue = [] → r = []) :
    let v := next s .pump
    next (extend s r) .pump = (extend v.1 r,v.2) := by
  cases h : s.queue with
  | nil => simp [extend,next,h,nonempty h]
  | cons j js =>
    simp only [extend,next,h,List.cons_append,deliver,settle]
    split <;> rfl

theorem pump_eq {b} (ok : sound (view b)) :
    ∃ q e, pump b = some (q,e) ∧ next (view b) .pump = (view q,e) ∧ sound (view q) := by
  have eq := (rotate b).1
  have full : sound (view (flush b)) := eq.symm ▸ ok
  have partialOK : sound (flush b).front := portion (tail:=(flush b).back.reverse) full
  let v := next (flush b).front .pump
  let q : Buffer := ⟨v.1,(flush b).back⟩
  have a : pump b = some (q,v.2) := by simp [pump,simulation partialOK,q,v]
  have c : next (view b) .pump = (view q,v.2) := by
    rw [← eq]
    exact carry (flush b).front (flush b).back.reverse
      (fun h => by rw [(rotate b).2 h];rfl)
  exact ⟨q,v.2,a,c,(preserve ok c).1⟩

structure Chunk where
  state : Buffer
  trace : List Event
  ans : Answer
  deriving Repr, DecidableEq

def unwrap (c : Chunk) : Batch := ⟨view c.state,c.trace,c.ans⟩

def drainFast (s : Buffer) (done : Nat) (rev : List Event) : Nat → Option Chunk
  | 0 => some ⟨s,rev.reverse,.ok done⟩
  | n+1 => do
    let (t,e) ← pump s
    match drain e with
    | some .zero => return ⟨t,rev.reverse,.ok done⟩
    | some .one => drainFast t (done+1) (e::rev) n
    | some .stale => return ⟨t,(e::rev).reverse,.error .stale⟩
    | some .exhausted => return ⟨t,(e::rev).reverse,.error .exhausted⟩
    | none => none

theorem fast_loop {s} (ok : sound (view s)) (n d rev) :
    (drainFast s d rev n).map unwrap = loop (view s) d rev n := by
  induction n generalizing s d rev with
  | zero => rfl
  | succ n ih =>
    obtain ⟨t,e,a,c,h⟩ := pump_eq ok
    rw [drainFast,loop,simulation ok,a,c]
    simp only [Option.bind_eq_bind,Option.bind]
    cases drain e with
    | none => rfl
    | some answer =>
      cases answer <;> try rfl
      exact ih h _ _

theorem batched {s} (ok : sound (view s)) (n) :
    (drainFast s 0 [] n).map unwrap = some (batch (view s) n) := by
  rw [fast_loop ok,evaluated ok]

end ActorBatches
