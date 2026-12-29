import WorkerStream.Claim

namespace WorkerProcess
open Functional.Wasm hiding Bytes Request header
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue WorkerStream

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-- A terminating waitid observation, including the number of interrupted
    attempts before a result. None denotes a non-interrupt error. -/
structure Query where
  interrupts : Nat := 0
  exited : Option Bool := some true

/-- Observations taken by one invocation of Running::finish. The direct
    kill result is ignored by the parent. A missing wait result is an IO
    error, distinct from successfully reaping a nonzero child. -/
structure Attempted where
  query : Query := {}
  group : Group := .signalled
  direct : Bool := true
  waited : Option Bool := some true

inductive Event where
  | interrupt
  | query (exited : Option Bool)
  | take
  | signal (group : Group)
  | direct (success : Bool)
  | wait (zero : Option Bool)
  | drop
deriving DecidableEq

def Query.trace (q : Query) : List Event :=
  List.replicate q.interrupts .interrupt ++ [.query q.exited]

def allowed (os : Platform) (exited : Bool) : Group → Bool
  | .signalled | .absent => true
  | .permission => os == .darwin && exited
  | .other => false

structure Report where
  trace : List Event
  taken : Bool
  ok : Bool

def actions (exited : Bool) (x : Attempted) : List Event :=
  [.take,.signal x.group] ++ (if exited then [] else [.direct x.direct]) ++ [.wait x.waited]

/-- The query precedes taking the child. After taking it, always try to
    wait even if the group signal fails. Only examine that signal's
    result after the wait returns. -/
def finish (os : Platform) (x : Attempted) : Report :=
  match x.query.exited with
  | none => ⟨x.query.trace,false,false⟩
  | some exited =>
    ⟨x.query.trace ++ actions exited x,true,
      match x.waited with
      | none => false
      | some zero => allowed os exited x.group && exited && zero⟩

def dropped (os : Platform) (x : Attempted) : List Event :=
  .drop :: (finish os x).trace

/-- Drop is a destructor. Even successful cleanup in Drop cannot rescue
    a failed explicit finish. It is called with a child only if the first
    query failed before the take. -/
def explicit (os : Platform) (x spare : Attempted) : Report :=
  let first := finish os x
  if first.taken then first
  else ⟨first.trace ++ dropped os spare,(finish os spare).taken,false⟩

def Accepted (os : Platform) (x : Attempted) : Prop :=
  x.query.exited = some true ∧
  (x.group = .signalled ∨ x.group = .absent ∨ (os = .darwin ∧ x.group = .permission)) ∧
  x.waited = some true

theorem taken_iff (os : Platform) (x : Attempted) : (finish os x).taken = true ↔ x.query.exited ≠ none := by
  cases h : x.query.exited <;> simp [finish,h]

theorem armed (os : Platform) (x spare : Attempted) (h : x.query.exited = none) :
    explicit os x spare =
      ⟨x.query.trace ++ dropped os spare,(finish os spare).taken,false⟩ := by
  simp [explicit,finish,h]

theorem disarmed (os : Platform) (x spare : Attempted) {b} (h : x.query.exited = some b) :
    explicit os x spare = finish os x ∧
      (finish os x).trace = x.query.trace ++ actions b x := by
  simp [explicit,finish,h]

theorem success_iff (os : Platform) (x spare : Attempted) : (explicit os x spare).ok = true ↔ Accepted os x := by
  cases h : x.query.exited with
  | none => simp [armed os x spare h,Accepted,h]
  | some b =>
    rw [(disarmed os x spare h).1]
    cases b <;> cases g : x.group <;> cases w : x.waited <;>
      simp [finish,Accepted,h,allowed,g,w]

theorem actions_once (b : Bool) (x : Attempted) :
    (actions b x).count .take = 1 ∧
    (actions b x).count (.signal x.group) = 1 ∧
    (actions b x).count (.wait x.waited) = 1 := by
  cases b <;> simp [actions]

theorem query_empty (q : Query) : q.trace.count .take = 0 := by
  apply List.count_eq_zero_of_not_mem
  simp [Query.trace,List.mem_replicate]

theorem finish_count (os : Platform) (x : Attempted) :
    (finish os x).trace.count .take = (finish os x).taken.toNat := by
  cases h : x.query.exited with
  | none => simp [finish,h,query_empty]
  | some b => simp [finish,h,List.count_append,query_empty,(actions_once b x).1]

theorem at_most_once (os : Platform) (x spare : Attempted) :
    (explicit os x spare).trace.count .take = (explicit os x spare).taken.toNat ∧
    (explicit os x spare).trace.count .take ≤ 1 := by
  have eq : (explicit os x spare).trace.count .take = (explicit os x spare).taken.toNat := by
    cases h : x.query.exited with
    | none =>
      rw [armed os x spare h]
      simp [dropped,List.count_append,query_empty,finish_count]
    | some b => rw [(disarmed os x spare h).1,finish_count]
  exact ⟨eq,by rw [eq]; cases (explicit os x spare).taken <;> decide⟩

/-- A successful explicit path includes one exit observation, one
    group signal and the confirmed wait, with no direct kill or Drop. -/
theorem success_trace {os x spare} (h : (explicit os x spare).ok = true) :
    (explicit os x spare).trace =
      x.query.trace ++ [.take,.signal x.group,.wait (some true)] := by
  obtain ⟨q,_,w⟩ := (success_iff ..).mp h
  rw [(disarmed os x spare q).1,(disarmed os x spare q).2]
  simp [actions,w]

end WorkerProcess
