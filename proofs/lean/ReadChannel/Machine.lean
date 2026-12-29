import ReadProvider.Prefix
namespace ReadChannel
open CsvRead ReadProvider

/-- Two distinct endpoints connected to one object. Tokens identify
    opening lifetimes, independently of the namespace after opening. -/
structure Pair where
  reader : IO.Handle
  writer : IO.Handle
  deriving Repr, DecidableEq

def linked (p : Pair) := p.writer.key = p.reader.key ∧ p.writer.token ≠ p.reader.token

inductive Event where
  | read (record : IO.Record)
  | send (writer : IO.Handle) (data : Bytes)
  | seal (writer : IO.Handle)
  | edit (change : Edit)
  deriving Repr, DecidableEq

/-- rest is only the queued bytes, never future input. -/
structure State where
  io : IO.State
  sealed : Bool
  deriving Repr, DecidableEq

def initial : State := ⟨IO.start [],false⟩

def active : IO.Phase → Bool
  | .closed _ => false
  | _ => true

def canSend : IO.Phase → Bool
  | .idle | .pending _ => true
  | _ => false

def extend (q : IO.State) (xs : Bytes) := {q with rest := q.rest ++ xs}

def move (p : Pair) (q : State) : Event → Option State
  | .edit _ => some q
  | .seal w =>
    if w = p.writer ∧ !q.sealed ∧ canSend q.io.phase
    then some {q with sealed := true} else none
  | .send w xs =>
    if w = p.writer ∧ !q.sealed ∧ canSend q.io.phase ∧ xs ≠ []
    then some {q with io := extend q.io xs} else none
  | .read e => do
    guard (e.2 ≠ IO.Op.bytes [] ∨ q.sealed = true)
    return {q with io := ← IO.step p.reader q.io e}

def step (p : Pair) (q : State) (ev : Event) :=
  if active q.io.phase then move p q ev else none

def run (p : Pair) (q : State) (es : List Event) := es.foldlM (step p) q

def Event.sent : Event → Bytes
  | .send _ xs => xs
  | _ => []

def Event.observed : Event → List IO.Record
  | .read e => [e]
  | _ => []

def sent (es : List Event) := es.flatMap Event.sent
def observed (es : List Event) := es.flatMap Event.observed

theorem append {p q xs ys} : run p q (xs ++ ys) =
    (run p q xs).bind (fun next => run p next ys) := by
  simp [run,List.foldlM_append]

theorem cons {p q x xs} : run p q (x::xs) =
    (step p q x).bind (fun next => run p next xs) := by rfl

theorem released {p} {q : State} {es r b} (h : q.io.phase = .closed b)
    (ok : run p q es = some r) : es = [] ∧ r = q := by
  cases es with
  | nil => simp [run] at ok;exact ⟨rfl,ok.symm⟩
  | cons x xs => simp [cons,step,h,active] at ok

end ReadChannel
