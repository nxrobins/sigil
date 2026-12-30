import WorkerStream.Claim

namespace WorkerLease
open Functional.Wasm hiding Bytes Request header
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue
open WorkerStream

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Each slot is a distinct allocation. Taking it out of the controller
    does not set its atomic flag. Clearing the value needs the write lock. -/
inductive Mode where
  | owned | taken | retiring | cleared
deriving DecidableEq, Repr, Inhabited

def accepting : Mode → Bool
  | .owned | .taken => true
  | _ => false

/-- Reader ids identify attempts, not threads. A queued attempt has
    passed the first flag load but does not yet hold the lock. A guard
    awaiting the second load already keeps the writer out. -/
structure Slot where
  mode : Mode := .owned
  strong : List Nat := []
  queued : List Nat := []
  guards : List Nat := []
  readers : List Nat := []
  failed : Bool := false
deriving DecidableEq, Repr, Inhabited

inductive Op where
  | upgrade (id : Nat)
  | first (id : Nat)
  | lock (id : Nat)
  | poisoned (id : Nat)
  | second (id : Nat)
  | probe (id : Nat) (healthy : Bool)
  | leave (id : Nat)
  | take | retire | clear
deriving DecidableEq, Repr

def unused (s : Slot) (i : Nat) :=
  !(s.strong.contains i || s.queued.contains i || s.guards.contains i || s.readers.contains i)

/-- An unavailable upgrade ends without touching the slot. We conservatively
    allow a successful weak upgrade even after clear, since an earlier
    upgraded handle may keep the allocation alive. No such upgrade can
    confer a new reader. Poisoned reads always terminate without entry.
    We coalesce rejection at the second load with guard release, making
    no claim about how soon the writer can run. -/
def enabled (s : Slot) : Op → Bool
  | .upgrade i => unused s i
  | .first i => s.strong.contains i
  | .lock i | .poisoned i => s.queued.contains i
  | .second i => s.guards.contains i && !(s.readers.contains i)
  | .probe i _ | .leave i => s.readers.contains i
  | .take => s.mode == .owned
  | .retire => s.mode == .taken
  | .clear => s.mode == .retiring && s.guards.isEmpty && s.readers.isEmpty

/-- Atomic store/load order and lock acquisition/release are observable
    steps. A probe that stores failure linearizes at that store. Otherwise
    its last atomic load can see success or a concurrent failure. The writer can reset the
    lease only for a different generation after the old slot drains. -/
def advance (s : Slot) : Op → Slot
  | .upgrade i => {s with strong := i :: s.strong}
  | .first i => {s with strong := s.strong.erase i, queued := if accepting s.mode then i :: s.queued else s.queued}
  | .lock i => {s with queued := s.queued.erase i, guards := i :: s.guards}
  | .poisoned i => {s with queued := s.queued.erase i}
  | .second i => {s with guards := s.guards.erase i, readers := if accepting s.mode then i :: s.readers else s.readers}
  | .probe _ good => {s with failed := s.failed || !good}
  | .leave i => {s with readers := s.readers.erase i}
  | .take => {s with mode := .taken}
  | .retire => {s with mode := .retiring}
  | .clear => {s with mode := .cleared}

def tick (s : Slot) (op : Op) : Option Slot :=
  if enabled s op then some (advance s op) else none

def replay : Slot → List Op → Option Slot
  | s, [] => some s
  | s, op :: ops => (tick s op).bind (fun next => replay next ops)

theorem cons_iff {s t : Slot} {op ops} :
    replay s (op :: ops) = some t ↔ enabled s op = true ∧ replay (advance s op) ops = some t := by
  cases h : enabled s op <;> simp [replay,tick,h]

theorem append_iff {s t : Slot} {xs ys} :
    replay s (xs ++ ys) = some t ↔ ∃ v, replay s xs = some v ∧ replay v ys = some t := by
  induction xs generalizing s with
  | nil => simp [replay]
  | cons x xs ih =>
    rw [List.cons_append,cons_iff,ih]
    simp only [cons_iff]
    grind

theorem one {s : Slot} {op} (h : enabled s op = true) :
    replay s [op] = some (advance s op) := cons_iff.mpr ⟨h,rfl⟩

end WorkerLease
