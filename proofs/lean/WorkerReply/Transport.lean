import WorkerReply.Codec

namespace WorkerReply
open Functional.Wasm hiding Bytes
open Functional.Wasm.Admission Functional.Wasm.Review

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-- Nanoseconds since entry, at the actual check sites. The conversion
    from the monotonic clock and the observations are trusted inputs. -/
def wall : Nat := 10000000000

inductive Outcome where
  | failed
  | deadline
  | received (wire : Bytes)
deriving DecidableEq

/-- A failed poll or finish yields none. Otherwise the observations
    are successful exit and elapsed time after group cleanup and wait.
    Poll times are sampled only while the child has not yet exited. -/
structure Exit where
  polls : List Nat
  finish : Option (Bool × Nat)

def complete (wire : Bytes) : List Nat → Option (Bool × Nat) → Outcome
  | elapsed :: later, status =>
    if elapsed < wall then complete wire later status else .deadline
  | [], some (true,elapsed) => if elapsed < wall then .received wire else .deadline
  | [], _ => .failed

def Clean (x : Exit) : Prop :=
  (∀ t ∈ x.polls, t < wall) ∧ ∃ t, x.finish = some (true,t) ∧ t < wall

theorem complete_iff (wire replyBytes : Bytes) (polls : List Nat) (status : Option (Bool × Nat)) :
    complete wire polls status = .received replyBytes ↔
      Clean ⟨polls,status⟩ ∧ replyBytes = wire := by
  induction polls with
  | nil =>
    cases status with
    | none => simp [complete,Clean]
    | some p =>
      rcases p with ⟨b,t⟩
      cases b
      · simp [complete,Clean]
      · simp [complete,Clean,eq_comm]
        grind
  | cons t ts ih =>
    by_cases ok : t < wall <;> simp [complete,ok,ih,Clean]

/-- A nonempty chunk is a read. An empty chunk represents an interrupted
    or would-block attempt. EOF has a separate final read observation. -/
structure Attempt where
  elapsed : Nat
  bytes : Bytes

structure Reads where
  parts : List Attempt
  lastCheck : Nat
  eof : Bool
  child : Exit

def drain (buf : Bytes) (r : Reads) : List Attempt → Outcome
  | [] =>
    if wall ≤ r.lastCheck then .deadline
    else if r.eof then complete buf r.child.polls r.child.finish
    else .failed
  | a :: rest =>
    if wall ≤ a.elapsed then .deadline
    else if (buf ++ a.bytes).length > 4148 then .failed
    else drain (buf ++ a.bytes) r rest

def collect (xs : List Attempt) : Bytes := xs.flatMap Attempt.bytes

def Finished (r : Reads) (xs : List Attempt) : Prop :=
  (∀ a ∈ xs, a.elapsed < wall) ∧ r.lastCheck < wall ∧ r.eof = true ∧ Clean r.child

theorem drain_iff (buf : Bytes) (r : Reads) (xs : List Attempt) (wire : Bytes)
    (bound : buf.length ≤ 4148) :
    drain buf r xs = .received wire ↔
      Finished r xs ∧ wire = buf ++ collect xs ∧ wire.length ≤ 4148 := by
  induction xs generalizing buf with
  | nil =>
    by_cases late : wall ≤ r.lastCheck
    · simp [drain,late,Finished,Nat.not_lt.mpr late]
    cases eof : r.eof
    · simp [drain,late,eof,Finished]
    simp [drain,late,eof,complete_iff,Finished,collect,Nat.lt_of_not_ge late]
    grind
  | cons a tail ih =>
    by_cases late : wall ≤ a.elapsed
    · simp [drain,late,Finished,Nat.not_lt.mpr late]
    have parts : collect (a :: tail) = a.bytes ++ collect tail := by simp [collect]
    by_cases large : (buf ++ a.bytes).length > 4148
    · rw [drain,if_neg late,if_pos large,parts,← List.append_assoc]
      simp only [reduceCtorEq,false_iff,not_and]
      intro _ eq
      rw [eq,List.length_append]
      omega
    rw [drain,if_neg late,if_neg large,ih _ (by omega),parts,List.append_assoc]
    simp [Finished,Nat.lt_of_not_ge late]

/-- Summarize image recheck, launch, request write and shutdown. A
    sent observation means the full request reached the send boundary. -/
inductive Start where
  | failed | deadline | sent (r : Reads)

def transport (request : Bytes) (events : Start) : Outcome :=
  if request.length > 4330754 then .failed else
    match events with
    | .failed => .failed
    | .deadline => .deadline
    | .sent r => drain [] r r.parts

def Received (request : Bytes) (events : Start) (wire : Bytes) : Prop :=
  request.length ≤ 4330754 ∧ ∃ r, events = .sent r ∧ Finished r r.parts ∧
    wire = collect r.parts ∧ wire.length ≤ 4148

theorem transport_iff (request : Bytes) (events : Start) (wire : Bytes) :
    transport request events = .received wire ↔ Received request events wire := by
  unfold transport
  split
  · rename_i large
    simp [Received,Nat.not_le.mpr large]
  · rename_i small
    cases events <;> simp [Received,Nat.le_of_not_gt small,drain_iff _ _ _ _ (by decide : [].length ≤ 4148)]

end WorkerReply
