import WriteIdentity.Directory

namespace WriteIdentity
open ReadProvider
open FileWrite (Bytes Path Object)

/-- Compute the final Unix file name before consulting the canonical
    parent observation. Slashes and dot components at the end disappear.
    A final parent component cannot name a file. -/
def leafOf (s : String) : Option Bytes := do
  let xs := s.toUTF8.data.toList.splitOn 47
  let leaf ← (xs.filter fun x => !x.isEmpty && x != [46]).getLast?
  if leaf == [46,46] then none else some leaf

structure Destination where
  parent : Path
  trail : Trail
  leaf : Bytes
  key : Nat
  deriving Repr, DecidableEq

def Destination.path (d : Destination) := d.parent ++ [d.leaf]
def Destination.slot (d : Destination) : Slot := (d.trail.key,d.leaf)
def Destination.obj (d : Destination) : Object := ⟨d.path,d.key⟩
def Destination.bind (d : Destination) : Edit := ⟨d.slot,some d.key⟩

/-- The parent observation is tied to the actual guest string. A new
    file has no initial object. The candidate key reserves one lifetime. -/
def select (f : System) (s : String) (wire : Bytes) (candidate : Nat) :
    Option Destination := do
  let p ← parse wire
  let t ← follow f.tree f.root p
  let leaf ← leafOf s
  guard (clean leaf)
  return ⟨p,t,leaf,(f.tree (t.key,leaf)).getD candidate⟩

structure Selected (f : System) (s : String) (wire : Bytes) (candidate : Nat)
    (d : Destination) : Prop where
  parent : parse wire = some d.parent
  trail : follow f.tree f.root d.parent = some d.trail
  leaf : leafOf s = some d.leaf
  cleanLeaf : clean d.leaf = true
  key : d.key = (f.tree d.slot).getD candidate

variable {f : System} {s : String} {wire : Bytes} {candidate : Nat} {d : Destination}

theorem selection : select f s wire candidate = some d ↔ Selected f s wire candidate d := by
  constructor
  · intro ok
    simp only [select,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨p,parse,t,hit,leaf,last,rest⟩ := ok
    by_cases valid : clean leaf = true
    · simp [guard,valid] at rest
      subst d; exact ⟨parse,hit,last,valid,rfl⟩
    · simp [guard,valid] at rest
  · intro ok
    obtain ⟨path,trail,leaf,valid,key⟩ := ok
    simp [select,path,trail,leaf,guard,valid]
    cases d; simp [Destination.slot] at key ⊢; exact key.symm

theorem canonical (a : Selected f s wire candidate d) :
    normal d.path = true ∧ wire = absolute d.parent ∧ parse (absolute d.path) = some d.path := by
  obtain ⟨parent,eq⟩ := decoded.mp a.parent
  have valid : normal d.path = true := by
    simp [Destination.path,normal,List.all_append,a.cleanLeaf,show d.parent.all clean = true from parent]
  exact ⟨valid,eq,render valid⟩

structure Job where
  before : Bytes
  path : Bytes
  reads : List Path
  writes : List Path

def Job.input (j : Job) (body : Bytes) : FileWrite.Input := ⟨j.before,j.path,body,[]⟩
def Job.request (j : Job) (body) := (j.input body).request j.reads j.writes

def Job.valid (j : Job) :=
  decide (j.before.length = 1024 ∧ j.path.length = 8 ∧ j.reads.length ≤ 256 ∧
    j.writes.length ≤ 256) && j.reads.all normal && j.writes.all normal

def Job.text (j : Job) := String.fromUTF8? (ByteArray.mk j.path.toArray)

def Job.grant (j : Job) (d : Destination) := first d.path j.writes

theorem grants (j : Job) (d : Destination) (body) :
    (j.grant d).isSome = (j.request body).allows d.path := by
  exact ReadProvider.grants ⟨[],j.writes,false⟩ d.path

theorem matched {j : Job} {g} (hit : j.grant d = some g) :
    g ∈ j.writes ∧ g <+: d.path ∧ ∃ before after, j.writes = before ++ g::after ∧
      ∀ other ∈ before, ¬ other <+: d.path := by
  obtain ⟨part,a,b,eq,skip⟩ := chosen hit
  exact ⟨by rw [eq]; simp,part,a,b,eq,skip⟩

end WriteIdentity
