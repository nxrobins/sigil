import ActorCounter.Progress

namespace ActorCounter

/-- Logical projection of successful audit writes, before retention.
    The labels are copied from the envelope. They do not select a handler. -/
inductive Notice where
  | load | spawned
  | queued (fromId : Option Nat) (label : String)
  | delivered (fromId : Option Nat) (label : String)
  deriving DecidableEq, Repr

def notice : Event → Option Notice
  | .accepted m => some (.queued m.sender m.label)
  | .popped m (.guest (.value _)) => some (.delivered m.sender m.label)
  | _ => none

theorem visible (m d) :
    notice (.popped m d) =
    if delivered d then some (.delivered m.sender m.label) else none := by
  cases d with
  | guest v => cases v <;> rfl
  | _ => rfl

structure Log where
  lost : Nat
  retained : List Notice
  deriving DecidableEq, Repr

def limit : Nat := 100000

def record (l : Log) (n : Notice) : Log :=
  let a := l.retained ++ [n]
  if a.length > limit * 2 then
    let drop := a.length - limit
    ⟨l.lost + drop,a.drop drop⟩
  else ⟨l.lost,a⟩

def Covers (l : Log) (full : List Notice) :=
  l.lost + l.retained.length = full.length ∧
  full.drop l.lost = l.retained ∧ l.retained.length ≤ limit * 2

theorem sequence (l full) (ok : Covers l full) (n) :
    Covers (record l n) (full ++ [n]) := by
  obtain ⟨eq,parts,_⟩ := ok
  have after : (full ++ [n]).drop l.lost = l.retained ++ [n] := by
    rw [List.drop_append_of_le_length (by omega),parts]
  simp only [record,Covers]
  split
  · next size =>
    refine ⟨?_,?_,?_⟩
    · simp only [List.length_drop,List.length_append,List.length_singleton] at *
      omega
    · rw [← List.drop_drop,after]
    · simp only [List.length_drop];omega
  next small =>
    exact ⟨by simp; omega,after,Nat.le_of_not_gt small⟩

def project (es : List Event) :=
  (es.filterMap notice).foldl record ⟨0,[.load,.spawned]⟩

theorem retention (es) : Covers (project es) ([.load,.spawned] ++ es.filterMap notice) := by
  have more (ns : List Notice) (l full) (ok : Covers l full) :
      Covers (ns.foldl record l) (full ++ ns) := by
    induction ns generalizing l full with
    | nil => simpa using ok
    | cons n ns ih =>
      simpa using ih _ _ (sequence l full ok n)
  exact more _ _ _ ⟨rfl,rfl,by decide⟩

theorem hides_failure (es : List Event) (m) :
    project (es ++ [.popped m (.guest .exhausted)]) = project es ∧
    project (es ++ [.popped m (.guest .stale)]) = project es := by
  simp [project,List.filterMap_append,notice]

end ActorCounter
