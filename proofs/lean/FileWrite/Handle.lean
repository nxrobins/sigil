import FileWrite.Provider

namespace FileWrite

inductive Status where
  | ok | zero | writeIO
  deriving DecidableEq, Repr

def Status.code : Status → Int
  | .ok => 0
  | .zero => Fault.zero.code
  | .writeIO => Fault.writeIO.code

/-- The request carries the full suffix. A positive return identifies
    bytes accepted by the same open file. Interrupted calls retry. -/
inductive Event where
  | offer (id : Object) (suffix : Bytes)
  | commit (id : Object) (bytes : Bytes)
  | interrupted | zero | failed
  | drop (id : Object)
  | reply (value : Int)
  deriving DecidableEq, Repr

inductive State where
  | ready (remaining : Bytes)
  | pending (remaining : Bytes)
  | closing (outcome : Status)
  | dropped (outcome : Status)
  | stopped (outcome : Status)
  deriving DecidableEq, Repr

def next (xs : Bytes) : State := if xs = [] then .closing .ok else .ready xs

def step (o : Object) : State → Event → Option State
  | .ready xs, .offer id ys =>
    if id = o ∧ ys = xs ∧ xs ≠ [] then some (.pending xs) else none
  | .pending xs, .commit id ys =>
    if id = o ∧ ys ≠ [] ∧ ys <+: xs then some (next (xs.drop ys.length)) else none
  | .pending xs, .interrupted => some (.ready xs)
  | .pending _, .zero => some (.closing .zero)
  | .pending _, .failed => some (.closing .writeIO)
  | .closing k, .drop id => if id = o then some (.dropped k) else none
  | .dropped k, .reply v => if v = k.code then some (.stopped k) else none
  | _, _ => none

def run (o : Object) (s : State) : List Event → Option State
  | [] => some s
  | e :: es => (step o s e).bind fun t => run o t es

def writes : List Event → Bytes
  | [] => []
  | .commit _ bs :: es => bs ++ writes es
  | _ :: es => writes es

theorem writes_append (a b) : writes (a ++ b) = writes a ++ writes b := by
  induction a with
  | nil => simp [writes]
  | cons e a ih => cases e <;> simp [writes, ih, List.append_assoc]

theorem run_append (o s a b) :
    run o s (a ++ b) = (run o s a).bind (fun t => run o t b) := by
  induction a generalizing s with
  | nil => rfl
  | cons e a ih => simp [run, ih, Option.bind_assoc]

theorem stopped (o k e es) : run o (.stopped k) (e :: es) = none := by
  cases e <;> rfl

/-- The independent projection records only delivered bytes. Handle
    drop closes the modelled lifetime, without asserting durable storage. -/
def Account (body done : Bytes) : State → Prop
  | .ready xs | .pending xs => xs ≠ [] ∧ done ++ xs = body
  | .closing k | .dropped k | .stopped k =>
    if k = .ok then done = body else done <+: body ∧ done ≠ body

theorem initial (done xs) : Account (done ++ xs) done (next xs) := by
  cases xs <;> simp [Account,next]

theorem shorter {body done xs : Bytes} (eq : done ++ xs = body) (ne : xs ≠ []) :
    done <+: body ∧ done ≠ body := by
  subst body
  exact ⟨⟨xs,rfl⟩,fun h => ne (by simpa using (List.append_cancel_left
    (show done ++ [] = done ++ xs from by simpa using h)).symm)⟩

theorem suffix_after_commit {xs ys : Bytes} (h : ys <+: xs) : ys ++ xs.drop ys.length = xs := by
  obtain ⟨rest,rfl⟩ := h
  simp

end FileWrite
