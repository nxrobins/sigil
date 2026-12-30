import ReadProvider.Open

namespace ReadProvider
open CsvRead ReadRuntime

/-- One observation for the one invocation. none after resolution
    represents no open attempt. A failed open is a distinct observation. -/
inductive Evidence where
  | quiet
  | missing (name : String)
  | resolved (name : String) (wire : Bytes) (attempt : Option Open)
  deriving Repr, DecidableEq

structure Reply where
  target : Option (String × Object)
  tx : Transfer
  deriving Repr, DecidableEq

def absent : Reply := ⟨none,.unopened⟩

def Reply.host (v : Reply) (a : Arena) : Host :=
  ⟨fun s => v.target.bind (fun (name,o) => if s = name then some o else none),
    fun p => match v.target with
      | some (_,o) => if p = o.path then v.tx else .unopened
      | none => .unopened,a⟩

def query (c : ReadStartup.Config) (r : Request) (b : Nat) : Option String :=
  if r.category ∧ b < 18446744073709551616 ∧ (ReadStartup.startup c r).failed = none ∧
    r.input.length ≤ pathLimit then r.text else none

def authorize (f : Installation) (roots : List Path) (p : Path) (a : Trail) :
    Option Open → Option Transfer
  | none => if (first p roots).isSome then none else some .unopened
  | some op => if (first p roots).isSome then transfer f p a op else none

/-- The observations carry outcomes of canonicalization. A successful
    resolution must supply canonical bytes and a traversable path. -/
def observe (f : Installation) (c : ReadStartup.Config) (r : Request) (b : Nat) :
    Evidence → Option Reply
  | .quiet => if query c r b = none then some absent else none
  | .missing s => if query c r b = some s then some absent else none
  | .resolved s wire attempt => do
    if query c r b ≠ some s then none else
      let p ← parse wire
      let trail ← follow f.table f.root p
      let t ← authorize f r.roots p trail attempt
      some ⟨some (s,⟨p,trail.key⟩),t⟩

variable {c : ReadStartup.Config} {r : Request} {f : Installation} {b : Nat}
    {s : String} {wire : Bytes} {op : Option Open} {v : Reply}

theorem asked : query c r b = some s ↔
    r.category = true ∧ b < 18446744073709551616 ∧ ReadStartup.Ready c r ∧
      r.input.length ≤ pathLimit ∧ r.text = some s := by
  unfold query
  rw [← ReadStartup.iff_ready]
  split <;> grind

theorem resolved : observe f c r b (.resolved s wire op) = some v ↔
    query c r b = some s ∧ ∃ p a t, parse wire = some p ∧
    follow f.table f.root p = some a ∧ authorize f r.roots p a op = some t ∧
    v = ⟨some (s,⟨p,a.key⟩),t⟩ := by
  simp only [observe]
  split
  next ne => simp [ne]
  next eq =>
    have eq := Classical.byContradiction eq
    simp only [eq,true_and,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq]
    grind

theorem granted {p a t what} :
    authorize f r.roots p a (some what) = some t ↔
    r.allows p = true ∧ transfer f p a what = some t := by
  rw [authorize,grants]
  cases r.allows p <;> simp

theorem denied {p a t} :
    authorize f r.roots p a none = some t ↔ r.allows p = false ∧ t = .unopened := by
  rw [authorize,grants]
  cases r.allows p <;> simp [eq_comm]

theorem identified {e} (seen : observe f c r b e = some v) {o} (opened : v.tx.opened = some o) :
    ∃ s, v.target = some (s,o) := by
  cases e with
  | quiet | missing =>
    simp only [observe] at seen
    split at seen <;> cases seen
    cases opened
  | resolved s wire op =>
    obtain ⟨_,p,a,t,_,hit,act,rfl⟩ := resolved.mp seen
    cases op with
    | none => cases (denied.mp act).2; cases opened
    | some what =>
      have eq := object hit (granted.mp act).2 opened
      exact ⟨s,by rw [eq]⟩

end ReadProvider
