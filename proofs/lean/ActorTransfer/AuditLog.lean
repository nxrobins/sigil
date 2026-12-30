import ActorTransfer.Progress

namespace ActorTransfer

/-- Notices for this fixed pair. Queued and synchronous calls to Tick
    have identical headers, but only sends join the FIFO. -/
inductive Notice where
  | load | main | start | worker | tick (parent : Bool)
  | done (parent : Bool) | restarted (n : Nat) | ready
  deriving Repr, DecidableEq

def opening : List Notice :=
  [.load,.main,.start,.worker,.tick true,.tick true,.done true,.tick true,.done true,.ready]

def importNotice : Action → Option Notice
  | .moved .. => some .worker
  | .queue .. | .request .. => some (.tick true)
  | .reply .. => some (.done true)
  | _ => none

theorem initial_log :
    [.load,.main,.start] ++ startup.filterMap importNotice ++ [.ready] = opening := by rfl

def notice : Event → Option Notice
  | .accepted j => some (.tick j.fromParent)
  | .attempted _ _ (some n) => some (.restarted n)
  | .attempted j ⟨_,_,.value _⟩ none => some (.done j.fromParent)
  | _ => none

/-- One-message drain returns one also on a successful restart.
    The internal reply word is only available to the calling actor. -/
inductive Drain where
  | zero | one | stale | exhausted
  deriving Repr, DecidableEq

def drain : Event → Option Drain
  | .idle => some .zero
  | .attempted _ _ (some _) => some .one
  | .attempted _ ⟨_,_,.value _⟩ none => some .one
  | .attempted _ ⟨_,_,.stale⟩ none => some .stale
  | .attempted _ ⟨_,_,.exhausted⟩ none => some .exhausted
  | _ => none

theorem restart_visibility (s : Service) (j : Job) (failedCall : failed
    (ActorCounter.contract j.expected j.steps s.count 5) = true) (room : s.restarts < 2) :
    drain (deliver s j).2 = some .one ∧ notice (deliver s j).2 = some (.restarted (s.restarts+1)) := by
  simp [deliver,settle,failedCall,room,drain,notice]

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
  (es.filterMap notice).foldl record ⟨0,opening⟩

theorem retention (es) : Covers (project es) (opening ++ es.filterMap notice) := by
  have more (ns : List Notice) (l full) (ok : Covers l full) :
      Covers (ns.foldl record l) (full ++ ns) := by
    induction ns generalizing l full with
    | nil => simpa using ok
    | cons n ns ih =>
      simpa using ih _ _ (sequence l full ok n)
  exact more _ _ _ ⟨rfl,rfl,by decide⟩


end ActorTransfer
