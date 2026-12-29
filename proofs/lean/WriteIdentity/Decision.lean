import WriteIdentity.Open

namespace WriteIdentity
open FileWrite (Bytes Path Object Lookup Opened World)
open ReadProvider (parse follow)

inductive Attempt where
  | denied | loop | failed | opened (handle : Handle)
  deriving Repr, DecidableEq

/-- A scoped observation of this exact guest name. The OS is trusted
    for the result of canonicalizing its parent. An absent parent and
    a failed canonicalization both take the missing route. -/
inductive Observation where
  | missing (name : String)
  | noName (name : String) (parent : Bytes)
  | resolved (name : String) (parent : Bytes) (candidate : Nat) (attempt : Attempt)
  deriving Repr, DecidableEq

inductive Route where
  | missing | noName
  | found (d : Destination) (a : Attempt)
  deriving Repr, DecidableEq

def Attempt.allowed (a : Attempt) := a != .denied

def Attempt.validate (f : System) (d : Destination) : Attempt → Bool
  | .opened h => accepts f d h
  | _ => true

/-- Necessary shape for a nonempty Unix parent. An empty parent
    canonicalization cannot yield a destination. The checked fragment
    uses NUL-free requests for successful canonicalization. -/
def hasParent (s : String) :=
  let parts := (s.toUTF8.data.toList.splitOn 47).filter fun x => !x.isEmpty && x != [46]
  !parts.isEmpty && (decide (2 ≤ parts.length) || s.startsWith "/" || s.startsWith "./")

def observe (f : System) (j : Job) (e : Observation) : Option Route := do
  guard j.valid
  let s ← j.text
  match e with
  | .missing name =>
    guard (s == name)
    return .missing
  | .noName name wire =>
    guard (s == name && !j.path.contains 0 && hasParent s && (leafOf s).isNone)
    let p ← parse wire
    let _ ← follow f.tree f.root p
    return .noName
  | .resolved name wire candidate a =>
    guard (s == name && !j.path.contains 0 && hasParent s)
    let d ← select f s wire candidate
    guard ((j.grant d).isSome == a.allowed && a.validate f d)
    return .found d a

structure Verified (f : System) (j : Job) (d : Destination) (a : Attempt)
    (s : String) (wire : Bytes) (k : Nat) : Prop where
  valid : j.valid = true
  text : j.text = some s
  noNul : j.path.contains 0 = false
  parentPossible : hasParent s = true
  loc : Selected f s wire k d
  auth : (j.grant d).isSome = a.allowed
  attempt : a.validate f d = true

variable {f : System} {j : Job} {d : Destination} {a : Attempt} {e : Observation}
  {s : String} {wire : Bytes} {k : Nat} {h : Handle}

theorem permit (b : Bool) {a : Unit} : (guard b : Option Unit) = some a ↔ b = true := by
  cases b <;> cases a <;> decide

theorem evidence {z} (ok : observe f j e = some z) :
    j.valid = true ∧ ∃ name, j.text = some name := by
  simp only [observe,Option.bind_eq_bind,Option.bind_eq_some_iff,permit] at ok
  obtain ⟨_,valid,name,text,_⟩ := ok
  exact ⟨valid,name,text⟩

theorem found : observe f j e = some (.found d a) ↔
    ∃ name parent key, e = .resolved name parent key a ∧ Verified f j d a name parent key := by
  constructor
  · intro ok
    simp only [observe,Option.bind_eq_bind,Option.bind_eq_some_iff,permit] at ok
    obtain ⟨_,valid,name,text,last⟩ := ok
    cases e with
    | missing n | noName n p =>
      simp [Option.bind_eq_some_iff] at last
    | resolved n p c x =>
      simp only [Option.bind_eq_some_iff] at last
      obtain ⟨_,cond,t,sel,_,auth,eq⟩ := last
      rw [permit,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at cond
      rw [permit,Bool.and_eq_true,beq_iff_eq] at auth
      cases eq
      obtain ⟨⟨rfl,no⟩,shape⟩ := cond
      exact ⟨name,p,c,rfl,valid,text,no,shape,selection.mp sel,auth.1,auth.2⟩
  · rintro ⟨name,p,c,rfl,ok⟩
    simp only [observe,ok.valid,ok.text,guard,ok.noNul,ok.parentPossible,selection.mpr ok.loc,ok.auth,
      ok.attempt,beq_self_eq_true,Bool.not_false,Bool.and_true,if_true,Option.bind_eq_bind,Option.bind_some]
    rfl

theorem opened (ok : Verified f j d (.opened h) s wire k) :
    Held f d h ∧ ∃ g, j.grant d = some g ∧ g ∈ j.writes ∧ g <+: d.path := by
  obtain ⟨g,hit⟩ := Option.isSome_iff_exists.mp (show (j.grant d).isSome = true from ok.auth)
  exact ⟨held.mp ok.attempt,g,hit,(matched hit).1,(matched hit).2.1⟩

def Route.lookup : Route → Lookup
  | .missing => .unresolved
  | .noName => .noName
  | .found d _ => .found d.obj

def Route.result : Route → Opened
  | .found _ (.opened h) => .createdOrTruncated ⟨h.path,h.key⟩
  | .found _ .loop => .noFollow
  | _ => .failed

/-- This one-call world supplies no observation for any other
    invocation. Only the checked path can return an opened object. -/
def Route.world (z : Route) (j : Job) : World :=
  ⟨fun name => if j.text = some name then z.lookup else .unresolved,
   fun p => match z with
     | .found target _ => if p = target.path then z.result else .failed
     | _ => .failed⟩

theorem stable {z body} (ok : observe f j e = some z) :
    FileWrite.Stable (j.request body) (z.world j) := by
  rintro obj xs actual ⟨name,_,lookup,_⟩ op
  cases z with
  | missing | noName => contradiction
  | found t att =>
    by_cases matchName : j.text = some name
    · simp [Route.world,Route.lookup,matchName] at lookup
      subst obj
      simp only [Route.world,Destination.obj,↓reduceIte] at op
      cases att with
      | denied | failed | loop => contradiction
      | opened fd =>
        obtain ⟨_,_,_,_,yes⟩ := found.mp ok
        have hold := (opened yes).1
        simp [Route.result,hold.key,hold.path] at op
        exact op.symm
    · simp [Route.world,matchName] at lookup

end WriteIdentity
