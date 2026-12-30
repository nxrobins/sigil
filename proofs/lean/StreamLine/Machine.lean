import StreamLine.Line

namespace StreamLine

/-- A single invocation, two distinct session identities, immutable grants.
    Session identities have no default association with file descriptors. -/
structure Policy where
  input : Nat
  output : Nat
  readGrant : Option Nat
  writeGrant : Option Nat
  capacity : Nat
deriving DecidableEq, Repr

def Granted (p : Policy) : Prop :=
  p.input ≠ p.output ∧ p.readGrant = some p.input ∧ p.writeGrant = some p.output ∧
  0 < p.capacity ∧ p.capacity ≤ 4096

instance (p : Policy) : Decidable (Granted p) := by unfold Granted; infer_instance

inductive Op where
  | start (input output : Nat)
  | read (id capacity : Nat)
  | write (id : Nat) (offer : Bytes)
  | close (id : Nat)
deriving DecidableEq, Repr

/-- Ticket numbers are local to one pair of sessions. A commit is an
    irreversible observation, separate from the reply. -/
inductive Event where
  | ask (ticket : Nat) (op : Op)
  | delay (ticket : Nat)
  | commit (ticket : Nat) (op : Op) (actual : Bytes)
  | reply (ticket : Nat) (ok : Bool)
  | cancel
deriving DecidableEq, Repr

inductive Task where
  | start
  | read
  | write (offer : Bytes) (found : Bool)
  | closeIn
  | closeOut
deriving DecidableEq, Repr

inductive Outcome where
  | ok | denied | failed (ticket : Nat) | cancelled
deriving DecidableEq, Repr

/-- No further request until the current ticket is settled. After
    cancellation the last transfer can still become visible. -/
inductive State where
  | ready (ticket : Nat) (task : Task)
  | pending (ticket : Nat) (task : Task) (cancelled : Bool)
  | held (ticket : Nat) (next : Option Task) (cancelled : Bool)
  | stop (result : Outcome)
deriving DecidableEq, Repr

def beginRun (p : Policy) : State :=
  if Granted p then .ready 0 .start else .stop .denied

def request (p : Policy) : Task → Op
  | .start => .start p.input p.output
  | .read => .read p.input p.capacity
  | .write xs _ => .write p.output xs
  | .closeIn => .close p.input
  | .closeOut => .close p.output

def legal (p : Policy) (t : Task) (xs : Bytes) : Bool :=
  match t with
  | .read => decide (xs.length ≤ p.capacity)
  | .write buf _ => !xs.isEmpty && xs.isPrefixOf buf
  | _ => xs.isEmpty

def advance (t : Task) (xs : Bytes) : Option Task :=
  match t with
  | .start => some .read
  | .read => if xs.isEmpty then some .closeIn else
      some (.write (scan xs) (xs.contains 10))
  | .write buf found =>
    let rest := buf.drop xs.length
    if rest.isEmpty then some (if found then .closeIn else .read)
    else some (.write rest found)
  | .closeIn => some .closeOut
  | .closeOut => none

def resume (n : Nat) : Option Task → State
  | none => .stop .ok
  | some t => .ready (n+1) t

def settle (n : Nat) (follow : Option Task) (cancelled ok : Bool) : State :=
  if cancelled then .stop .cancelled else if ok then resume n follow else .stop (.failed n)

def step (p : Policy) : State → Event → Option State
  | .ready n t, .ask k op =>
    if k = n ∧ op = request p t then some (.pending n t false) else none
  | .ready .., .cancel => some (.stop .cancelled)
  | .pending n t false, .cancel => some (.pending n t true)
  | .held n t false, .cancel => some (.held n t true)
  | s@(.pending n ..), .delay k | s@(.held n ..), .delay k =>
    if k = n then some s else none
  | .pending n t c, .commit k op xs =>
    if k = n ∧ op = request p t ∧ legal p t xs then some (.held n (advance t xs) c)
    else none
  | .pending n _ c, .reply k false =>
    if k = n then some (settle n none c false) else none
  | .held n t c, .reply k ok =>
    if k = n then some (settle n t c ok) else none
  | _, _ => none

def run (p : Policy) (s : State) : List Event → Option State
  | [] => some s
  | e :: es => (step p s e).bind fun next => run p next es

def replay (p : Policy) := run p (beginRun p)

theorem join (p s a b) :
    run p s (a ++ b) = (run p s a).bind fun t => run p t b := by
  induction a generalizing s with
  | nil => rfl
  | cons e es ih => simp only [List.cons_append,run]; cases step p s e <;> simp [ih]

theorem stopped (p o e es) : run p (.stop o) (e :: es) = none := by
  cases e <;> rfl

theorem no_grants {p : Policy} (h : ¬Granted p) :
    replay p [] = some (.stop .denied) ∧ ∀ e es, replay p (e :: es) = none := by
  simp only [replay,beginRun,if_neg h]
  exact ⟨rfl,stopped p .denied⟩

end StreamLine
