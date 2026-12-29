import ReadProvider.Tree

namespace ReadProvider.IO
open CsvRead

/-- A single scoped open instance. token identifies a handle lifetime,
    independently of the object lifetime key. -/
structure Handle where
  token : Nat
  key : Nat
  deriving DecidableEq, Repr

inductive Op where
  | ask (capacity : Nat)
  | bytes (xs : Bytes)
  | retry
  | error
  | abort
  | release
  deriving DecidableEq, Repr

abbrev Record := Handle × Op

inductive Phase where
  | idle
  | pending (capacity : Nat)
  | ended (success : Bool)
  | closed (success : Bool)
  deriving DecidableEq, Repr

structure State where
  phase : Phase
  kept : Bytes
  rest : Bytes
  deriving DecidableEq, Repr

def start (source : Bytes) : State := ⟨.idle,[],source⟩

def payload : Record → Bytes
  | (_, .bytes xs) => xs
  | _ => []

/-- Logical positive-capacity reads for one regular-file snapshot.
    Interrupted is retried. An empty success signals EOF. A non-retryable
    failure may follow a committed prefix. Release models the scope exit. -/
def advance (q : State) (op : Op) : Option State :=
  match q.phase,op with
  | .idle,.ask n =>
    if 0 < n ∧ n ≤ 9223372036854775807 then some {q with phase := .pending n} else none
  | .idle,.abort => some {q with phase := .ended false}
  | .pending _,.retry => some {q with phase := .idle}
  | .pending _,.error => some {q with phase := .ended false}
  | .pending _,.bytes [] =>
    if q.rest = [] then some {q with phase := .ended true} else none
  | .pending n,.bytes (x::xs) =>
    let part := x::xs
    if part.length ≤ n ∧ part <+: q.rest then
      some ⟨.idle,q.kept ++ part,q.rest.drop part.length⟩
    else none
  | .ended ok,.release => some {q with phase := .closed ok}
  | _,_ => none

def step (h : Handle) (q : State) (e : Record) : Option State :=
  if e.1 = h then advance q e.2 else none

def run (h : Handle) (q : State) (events : List Record) :=
  events.foldlM (step h) q

def finish (p : Path) (h : Handle) (q : State) : Option Transfer :=
  match q.phase with
  | .closed true => some (.complete ⟨p,h.key⟩ q.kept)
  | .closed false => some (.interrupted ⟨p,h.key⟩ q.kept)
  | _ => none

def replay (p : Path) (h : Handle) (source : Bytes) (events : List Record) :=
  (run h (start source) events).bind (finish p h)

variable {q r : State} {h : Handle} {e : Record} {es : List Record} {p : Path}

theorem transition (ok : step h q e = some r) :
    e.1 = h ∧ r.kept = q.kept ++ payload e ∧ payload e ++ r.rest = q.rest ∧
    (r.phase = .ended true → r.rest = []) ∧
    (∀ n, r.phase = .pending n → 0 < n ∧ n ≤ 9223372036854775807) := by
  rcases e with ⟨k,op⟩
  simp only [step] at ok
  split at ok
  next eq =>
    subst k
    unfold advance at ok
    split at ok
    all_goals try dsimp only at ok
    all_goals try split at ok
    all_goals try contradiction
    all_goals cases ok
    all_goals simp [payload] <;> try assumption
    all_goals try grind
    rename_i x xs _ bound
    have eq := List.take_append_drop (x::xs).length q.rest
    rw [← List.prefix_iff_eq_take.mp bound.2] at eq
    exact eq
  next => contradiction

theorem chain (ok : run h q es = some r) :
    (∀ e ∈ es, e.1 = h) ∧ r.kept = q.kept ++ es.flatMap payload ∧
      es.flatMap payload ++ r.rest = q.rest := by
  induction es generalizing q with
  | nil => simp [run] at ok; cases ok; simp
  | cons e es ih =>
    simp only [run,List.foldlM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨mid,move,tail⟩ := ok
    obtain ⟨handle,kept,rest,_⟩ := transition move
    obtain ⟨all,more,final⟩ := ih tail
    simp [handle,more,kept,final,rest]
    exact fun a b mem => all (a,b) mem

end ReadProvider.IO
