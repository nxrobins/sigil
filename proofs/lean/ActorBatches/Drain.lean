import ActorTransfer.Witness

namespace ActorBatches
open ActorTransfer

inductive Fault where
  | stale | exhausted
  deriving DecidableEq, Repr

inductive Answer where
  | ok (processed : Nat)
  | error (reason : Fault)
  deriving DecidableEq, Repr

structure Batch where
  final : Service
  events : List Event
  reply : Answer
  deriving DecidableEq, Repr

/-- Raw guest errors propagate only after supervision stops recovering.
    A recovered error counts as one processed message. -/
def fault : Event → Option Fault
  | .attempted _ ⟨_,_,.stale⟩ none => some .stale
  | .attempted _ ⟨_,_,.exhausted⟩ none => some .exhausted
  | _ => none

def prepend (e : Event) (b : Batch) : Batch :=
  ⟨b.final,e :: b.events,match b.reply with
    | .ok n => .ok (n+1)
    | .error f => .error f⟩

def empty (s : Service) : Batch := ⟨s,[],.ok 0⟩

/-- Specification by removing the head before running the handler.
    The first unrecovered error is part of the attempted prefix. -/
def batch (s : Service) : Nat → Batch
  | 0 => empty s
  | n+1 =>
    match s.queue with
    | [] => empty s
    | j::js =>
      let (t,e) := deliver {s with queue := js} j
      match fault e with
      | some f => ⟨t,[e],.error f⟩
      | none => prepend e (batch t n)

/-- Operational loop with a running successful count and reverse trace,
    using the instruction evaluator and the single-drain API projection. -/
def loop (s : Service) (done : Nat) (rev : List Event) : Nat → Option Batch
  | 0 => some ⟨s,rev.reverse,.ok done⟩
  | n+1 => do
    let (t,e) ← concrete s .pump
    match drain e with
    | some .zero => return ⟨t,rev.reverse,.ok done⟩
    | some .one => loop t (done+1) (e::rev) n
    | some .stale => return ⟨t,(e::rev).reverse,.error .stale⟩
    | some .exhausted => return ⟨t,(e::rev).reverse,.error .exhausted⟩
    | none => none

def resume (done : Nat) (rev : List Event) (b : Batch) : Batch :=
  ⟨b.final,rev.reverse ++ b.events,match b.reply with
    | .ok n => .ok (done+n)
    | .error f => .error f⟩

theorem push (d rev e b) : resume (d+1) (e::rev) b = resume d rev (prepend e b) := by
  cases b with
  | mk t es reply =>
    cases reply <;> simp [resume,prepend,Nat.add_comm,Nat.add_left_comm]

theorem classify (s j) :
    let e := (deliver s j).2
    drain e = some (match fault e with
      | none => .one
      | some .stale => .stale
      | some .exhausted => .exhausted) := by
  generalize eq : (deliver s j).2 = e
  unfold deliver settle at eq
  split at eq
  all_goals
    cases eq
    simp only
    generalize ActorCounter.contract _ _ _ _ = raw
    cases raw with
    | mk c f result => cases result <;> rfl

theorem loop_exact {s} (ok : sound s) (n d rev) :
    loop s d rev n = some (resume d rev (batch s n)) := by
  induction n generalizing s d rev with
  | zero => simp [loop,resume,batch,empty]
  | succ n ih =>
    rw [loop,simulation ok]
    cases q : s.queue with
    | nil => simp [next,batch,q,drain,resume,empty]
    | cons j js =>
      let cut := {s with queue := js}
      obtain ⟨t,e,eq⟩ := show ∃ t e, deliver cut j = (t,e) from ⟨_,_,rfl⟩
      have good := (deliver_ok (shorter ok q) j).1
      have event := classify cut j
      unfold cut at eq event
      rw [eq] at good event
      simp only [batch,next,q,eq,Option.bind_eq_bind,Option.bind]
      cases f : fault e with
      | none =>
        simp only [f] at event
        rw [event]
        exact (ih good (d+1) (e::rev)).trans (congrArg some (push _ _ _ _))
      | some reason =>
        cases reason <;> simp only [f] at event <;> simp [event,resume]

theorem evaluated {s} (ok : sound s) (n) : loop s 0 [] n = some (batch s n) := by
  rw [loop_exact ok]
  cases batch s n with
  | mk t es reply => cases reply <;> simp [resume]

end ActorBatches
