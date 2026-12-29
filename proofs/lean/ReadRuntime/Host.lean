import ReadRuntime.Allocation

namespace ReadRuntime
open CsvRead

structure Host where
  lookup : String → Option Object
  fetch : Path → Transfer
  arena : Arena

/-- Pure mathematical projection. Storage is relevant only for an
    authorized complete transfer at the one selected path. No OS call
    is performed to construct or run this model. -/
def Host.world (h : Host) (r : Request) : World :=
  ⟨h.lookup,h.fetch,
    match r.text.bind h.lookup with
    | some o =>
      if r.allows o.path then
        match h.fetch o.path with
        | .complete _ xs => (allocate h.arena r.bump xs.length).status
        | _ => .unavailable
      else .unavailable
    | none => .unavailable⟩

/-- The extra observations belong to a private proof record. Only
    the denial hook corresponds to an explicit shim tracing site. -/
inductive Action where
  | model (e : Event)
  | exports
  | arguments
  | grantSnapshot
  | diagnostic (name : String) (code : Int) (size : Nat)
  | measure (length : Nat)
  | grow (pages : Nat) (ok : Bool)
  | set (bump : Nat) (ok : Bool)
  | copy (start length : Nat) (ok : Bool)
  | releasePath
  | releaseBytes
  deriving DecidableEq, Repr

def Action.project : Action → Option Event
  | .model e => some e
  | _ => none

def Action.hook : Action → Option (String × Int × Nat)
  | .diagnostic s v n => some (s,v,n)
  | _ => none

abbrev Journal := List Action
def visible (j : Journal) : List Event := j.filterMap Action.project
def hooks (j : Journal) := j.filterMap Action.hook

theorem visible_append (x y) : visible (x ++ y) = visible x ++ visible y :=
  List.filterMap_append

theorem hooks_append (x y) : hooks (x ++ y) = hooks x ++ hooks y :=
  List.filterMap_append

structure Exit where
  journal : Journal
  result : Response
  deriving DecidableEq, Repr

def Exit.history (o : Exit) : History := ⟨visible o.journal,o.result⟩

def Exit.raw (o : Exit) : Int :=
  match o.result with
  | .error e => -(Int.ofNat e.code)
  | .data p xs => pack p xs.length

def emit (j : Journal) (v : Response) : Exit :=
  ⟨j ++ [.model (.reply v.raw)],v⟩

def Allocation.changes (s : Allocation) (p : Nat) (xs : Bytes) : Journal :=
  let k := p+xs.length
  (s.grew.toList.map fun (n,ok) => Action.grow n ok) ++
  (s.set.toList.map fun ok => Action.set k ok) ++
  (if s.set == some true then [.model (.bump p k)] else []) ++
  (s.wrote.toList.map fun ok => Action.copy p xs.length ok) ++
  (if s.wrote == some true then [.model (.write p xs)] else [])

def Allocation.response (s : Allocation) (p : Nat) (xs : Bytes) : Response :=
  if s.set != some true then .error .reserve
  else if s.wrote != some true then .error .copy
  else .data p xs

theorem output_agrees {r : Request} {a : Arena} (xs : Bytes)
    (room : r.bump + xs.length ≤ memoryLimit) (j : Journal) :
    let s := allocate a r.bump xs.length
    let out := emit (j ++ s.changes r.bump xs ++ [.releaseBytes]) (s.response r.bump xs)
    out.history = place r.bump s.status xs (visible j) ∨ fileLimit < xs.length := by
  by_cases big : fileLimit < xs.length
  · exact Or.inr big
  refine Or.inl ?_
  rw [choices room]
  have within := Nat.not_lt.mpr room
  by_cases fit : r.bump + xs.length ≤ a.size <;> cases a.growOK <;> cases hs : a.setOK <;>
    cases hw : a.copyOK <;>
    simp [place,big,within,fit,commit,Allocation.changes,Allocation.status,Allocation.response,
      hs,hw,Exit.history,emit,visible,Action.project,finish]

theorem no_hook (s : Allocation) (p xs) : hooks (s.changes p xs) = [] := by
  rcases s with ⟨g,u,w⟩
  cases g <;> cases u <;> cases w <;>
    simp [Allocation.changes,hooks,Action.hook] <;> split <;> simp [Action.hook]

end ReadRuntime
