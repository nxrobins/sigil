import WorkerRequest.Claim

namespace WorkerStream
open Functional.Wasm hiding Bytes Request header
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-- One direction of the private socket pair. A schedule supplies
    lengths and times, never a byte. The OS assumption is reliable
    FIFO delivery and exclusive endpoints. -/
inductive Mode where
  | request | response
deriving DecidableEq

def limit : Mode → Nat
  | .request => 4330754
  | .response => 4148

inductive Action where
  | write (count time : Nat)
  | read (count time : Nat)
  | retryWrite (time : Nat)
  | retryRead (time : Nat)
  | closeWrite
  | fault

structure Queue where
  source : Bytes
  pending : Bytes := []
  parts : List Attempt := []
  closed : Bool := false

inductive Result (α : Type) where
  | failed
  | deadline
  | ok (value : α)

def buffer (q : Queue) : Bytes := collect q.parts

def content (q : Queue) : Bytes := buffer q ++ (q.pending ++ q.source)

/-- Parent retries for EINTR and EAGAIN have the same effect on bytes.
    The parent checks elapsed time before every write on the request
    and every read on the response. Child timestamps are immaterial. -/
def attempt (m : Mode) (q : Queue) : Action → Result Queue
  | .write n t =>
    if m = .request ∧ wall ≤ t then .deadline
    else if q.closed = true ∨ n = 0 ∨ q.source.length < n then .failed
    else .ok {q with source := q.source.drop n, pending := q.pending ++ q.source.take n}
  | .retryWrite t =>
    if m = .request ∧ wall ≤ t then .deadline
    else if q.closed = true ∨ q.source = [] then .failed else .ok q
  | .read n t =>
    if m = .response ∧ wall ≤ t then .deadline
    else if n = 0 ∨ q.pending.length < n ∨ limit m < (buffer q).length + n then .failed
    else .ok {q with pending := q.pending.drop n, parts := q.parts ++ [⟨t,q.pending.take n⟩]}
  | .retryRead t =>
    if m = .response ∧ wall ≤ t then .deadline
    else .ok {q with parts := q.parts ++ [⟨t,[]⟩]}
  | .closeWrite =>
    if q.closed = true ∨ q.source ≠ [] then .failed else .ok {q with closed := true}
  | .fault => .failed

/-- Failed operations stop the exchange. The extra byte in both
    readers is a sentinel. Observing it can never be a successful step. -/
def play (m : Mode) (q : Queue) : List Action → Result Queue
  | [] => .ok q
  | action :: rest =>
    match attempt m q action with
    | .ok next => play m next rest
    | .failed => .failed
    | .deadline => .deadline

theorem appended (q : Queue) (t : Nat) (chunk : Bytes) :
    buffer {q with parts := q.parts ++ [⟨t,chunk⟩]} = buffer q ++ chunk := by
  simp [buffer,collect]

theorem preserves {m q a next} (h : attempt m q a = .ok next) :
    content next = content q := by
  cases a <;> simp only [attempt] at h <;> (try split_ifs at h) <;> cases h <;>
    simp [content,buffer,collect,List.append_assoc,List.take_append_drop]
  rw [← List.append_assoc,List.take_append_drop]

def Sound (m : Mode) (q : Queue) : Prop :=
  (q.closed = true → q.source = []) ∧ (buffer q).length ≤ limit m ∧
  (m = .response → ∀ a ∈ q.parts, a.elapsed < wall)

theorem start_sound (m : Mode) (xs : Bytes) : Sound m {source := xs} := by
  simp [Sound,buffer,collect]

theorem step_sound {m q a next} (h : attempt m q a = .ok next) (prev : Sound m q) :
    Sound m next := by
  obtain ⟨empty,size,times⟩ := prev
  cases a <;> simp only [attempt] at h <;> (try split_ifs at h) <;> cases h <;>
    simp only [Sound,buffer,collect,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.length_append,List.length_take,List.mem_append,List.mem_singleton] at *
  all_goals grind

theorem invariant {m xs q actions last} (h : play m q actions = .ok last)
    (s : Sound m q) (eq : content q = xs) :
    Sound m last ∧ content last = xs := by
  induction actions generalizing q with
  | nil => cases h; exact ⟨s,eq⟩
  | cons a as ih =>
    unfold play at h
    cases hh : attempt m q a <;> rw [hh] at h <;> try contradiction
    exact ih h (step_sound hh s) ((preserves hh).trans eq)
end WorkerStream
