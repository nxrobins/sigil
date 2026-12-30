import FileWrite.Decode

namespace FileWrite

/-- Metadata mediation is visible separately from payload effects. Entry
    instrumentation says Allowed unconditionally and is not a permission. -/
inductive Mediation where
  | enter
  | parent (name : String)
  | resolved (l : Lookup)
  | check (p : Path) (allow : Bool)
  | openUnix (p : Path)
  deriving DecidableEq, Repr

inductive Decision where
  | early (f : Fault)
  | reject (f : Fault)
  | transfer (actual : Object) (body : Bytes)
  deriving DecidableEq, Repr

structure Gate where
  mediation : List Mediation
  result : Decision
  deriving DecidableEq, Repr

def checked (s : String) (o : Object) (allowed : Bool) : List Mediation :=
  [.enter, .parent s, .resolved (.found o), .check o.path allowed]

def mediate (r : Request) (w : World) : Gate :=
  match decode r.guest with
  | .error f => ⟨[.enter], .early f⟩
  | .ok (s,xs) =>
    match w.parentAndLeaf s with
    | .unresolved => ⟨[.enter,.parent s,.resolved .unresolved], .early .unresolved⟩
    | .noName => ⟨[.enter,.parent s,.resolved .noName], .early .noName⟩
    | .found o =>
      if r.allows o.path then
        ⟨checked s o true ++ [.openUnix o.path],
          match w.openUnix o.path with
          | .noFollow => .reject .noFollow
          | .failed => .reject .openIO
          | .createdOrTruncated actual => .transfer actual xs⟩
      else ⟨checked s o false, .reject .denied⟩

variable {r : Request} {w : World} {s : String} {xs : Bytes} {o : Object}

theorem denied (d : decode r.guest = .ok (s,xs)) (l : w.parentAndLeaf s = .found o)
    (n : ¬ ∃ root ∈ r.writeRoots, root <+: o.path) :
    mediate r w = ⟨checked s o false, .reject .denied⟩ := by
  simp only [mediate,d,l,allows_iff,if_neg n]

theorem opens_only {p} (h : Mediation.openUnix p ∈ (mediate r w).mediation) :
    ∃ target body, Authorized r w target body ∧ p = target.path := by
  unfold mediate at h
  split at h
  · simp at h
  · rename_i name body d
    split at h <;> try simp at h
    rename_i target l
    split at h
    · rename_i a
      simp [checked] at h
      exact ⟨target,body,⟨name,d,l,(allows_iff ..).mp a⟩,h⟩
    · simp [checked] at h

theorem transferred (stable : Stable r w)
    (h : (mediate r w).result = .transfer o xs) :
    Authorized r w o xs ∧ w.openUnix o.path = .createdOrTruncated o ∧
    ∃ name, decode r.guest = .ok (name,xs) ∧
      (mediate r w).mediation = checked name o true ++ [.openUnix o.path] := by
  unfold mediate at h
  split at h
  · contradiction
  · rename_i name body d
    split at h <;> try contradiction
    rename_i target l
    split at h
    · rename_i a
      dsimp only at h
      split at h <;> try contradiction
      rename_i actual op
      cases h
      have ok : Authorized r w target xs := ⟨name,d,l,(allows_iff ..).mp a⟩
      have eq := stable _ _ _ ok op
      subst o
      exact ⟨ok,op,name,d,by simp only [mediate,d,l,a,if_true]⟩
    · contradiction

theorem admitted (h : Authorized r w o xs) (op : w.openUnix o.path = .createdOrTruncated o) :
    (mediate r w).result = .transfer o xs := by
  obtain ⟨s,d,l,a⟩ := h
  simp only [mediate,d,l,allows_iff,if_pos a,op]

end FileWrite
