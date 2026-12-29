import ReadChannel.Prefix
import ReadProvider.Witness
namespace ReadChannel
open CsvRead ReadProvider

open ReadRuntime

/-- Private coordinator inputs. The file binding and two scoped handles
    are selected separately from the submitted service events. -/
structure Scope where
  pair : Pair
  root : Nat
  table : ReadProvider.Tree
  changes : List Edit
  path : Path
  queryName : String
  config : ReadStartup.Config
  request : Request
  budget : Nat

def Scope.checkTrail (d : Scope) (a : Trail) : Prop :=
  linked d.pair ∧ rootsOK d.request = true ∧
  query d.config d.request d.budget = some d.queryName ∧
  normal d.path = true ∧ d.request.allows d.path = true ∧
  apart a d.changes = true ∧
  (follow (applyEdits d.table d.changes) d.root d.path).map Trail.key =
    some d.pair.reader.key

instance (d : Scope) (a : Trail) : Decidable (Scope.checkTrail d a) := by
  unfold Scope.checkTrail linked;infer_instance

def precheck (s : ReadStartup.Subject) (d : Scope) : Option Trail := do
  guard (ReadStartup.accepts s)
  let a ← follow d.table d.root d.path
  guard (Scope.checkTrail d a)
  return a

def accept (s : ReadStartup.Subject) (d : Scope) (es : List ReadChannel.Event) : Option State :=
  (precheck s d).bind fun _ => run d.pair initial es

variable {s : ReadStartup.Subject} {d : Scope} {a : Trail} {es : List ReadChannel.Event} {r : State}

theorem opened : precheck s d = some a ↔
    ReadStartup.accepts s = true ∧ follow d.table d.root d.path = some a ∧ Scope.checkTrail d a := by
  cases ok : ReadStartup.accepts s with
  | false => simp [precheck,ok,guard,failure]
  | true =>
    cases hit : follow d.table d.root d.path with
    | none => simp [precheck,ok,guard,hit]
    | some t =>
      by_cases yes : Scope.checkTrail d t <;> simp [precheck,ok,guard,hit,yes,failure]
      · exact fun h => h ▸ yes
      intro h
      exact h ▸ yes

theorem accepted : accept s d es = some r ↔
    (∃ a, precheck s d = some a) ∧ run d.pair initial es = some r := by
  simp [accept,Option.bind_eq_some_iff,exists_and_right]

theorem binding (h : precheck s d = some a) :
    d.pair.reader.key = a.key ∧ d.pair.writer.key = a.key ∧
    d.pair.reader.token ≠ d.pair.writer.token ∧ d.request.allows d.path = true ∧
    ∀ before, before <+: d.changes →
      follow (applyEdits d.table before) d.root d.path = some a := by
  obtain ⟨_,hit,⟨same,neq⟩,_,_,_,g,safe,eq⟩ := opened.mp h
  rw [protected_prefix hit safe (List.prefix_refl _)] at eq
  have key := (Option.some.inj eq).symm
  exact ⟨key,same.trans key,Ne.symm neq,g,fun _ cut => protected_prefix hit safe cut⟩

theorem no_access (no : ¬ linked d.pair ∨ d.request.allows d.path = false ∨
    ReadStartup.accepts s = false ∨ query d.config d.request d.budget = none)
    (es) : accept s d es = none := by
  cases out : accept s d es with
  | none => rfl
  | some state =>
    obtain ⟨⟨a,ok⟩,_⟩ := accepted.mp out
    obtain ⟨v,_,same,_,queryOK,_,g,_⟩ := opened.mp ok
    rcases no with bad|bad|bad|bad
    · contradiction
    · rw [bad] at g;contradiction
    · rw [bad] at v;contradiction
    · rw [bad] at queryOK;contradiction

end ReadChannel
