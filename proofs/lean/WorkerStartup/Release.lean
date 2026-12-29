import WorkerStartup.Reservation

namespace WorkerStartup
open Functional.Wasm hiding Bytes Request header
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue WorkerStream

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-- Observations of a decoded stable certificate, with the security profile
    kept separate from the fresh installation exchange. -/
structure Certificate where
  version : Nat := 9
  formal : Bool := true
  solver : Bool := true
  consumed : Option Nat := none
  hits : Nat := 0
  misses : Nat := 0
  effects : List String := []
  canonical : Bool := true

def Certificate.valid (v : Certificate) : Bool :=
  v.version == 9 && v.formal && v.solver && v.consumed.isNone &&
  v.hits == 0 && v.misses == 0 && v.effects.all (· == "Alloc") && v.canonical

theorem certificate_iff (v : Certificate) :
    v.valid = true ↔ v.version = 9 ∧ v.formal = true ∧ v.solver = true ∧
    v.consumed = none ∧ v.hits = 0 ∧ v.misses = 0 ∧
    (∀ x ∈ v.effects, x = "Alloc") ∧ v.canonical = true := by
  simp [Certificate.valid,and_assoc]

structure Release where
  privateDir : Bool := true
  companion : Fault := none
  source : Fault := none
  bundle : Fault := none
  signature : Fault := none
  certificate : Fault := none
  observed : Certificate := {}
  bytes : Nat := 64
  elapsed : Nat := 0

def first (a b : Fault) : Fault := match a with
  | none => b
  | some c => some c

theorem first_iff (a b : Fault) : first a b = none ↔ a = none ∧ b = none := by
  cases a <;> simp [first]

def load (r : Release) (companionOK : Bool) : List Check :=
  [("release", test r.privateDir unmet),
   ("companion",first r.companion (test companionOK)),
   ("source",r.source), ("bundle",r.bundle), ("signature",r.signature),
   ("certificate",first r.certificate (test r.observed.valid)),
   ("early",test (decide (r.elapsed < wall)) unmet),
   ("install",test (r.bytes == 64))]

theorem loaded {r : Release} {b} (ok : good (load r b)) :
    b = true ∧ r.observed.valid = true ∧ r.elapsed < wall ∧ r.bytes = 64 := by
  simp [load,good,first_iff,test_ok (by decide : rejected ≠ none),
    test_ok (by decide : unmet ≠ none)] at ok
  tauto

/-- The worker checks its own deadline relative to installation start.
    The outer samples are taken relative to the entry of Required::open. -/
structure Dispatch where
  before : WorkerLease.Readback
  active : Nat := 0
  subject : Fault := none
  auth : Bool := true
  again : Bool := true
  after : WorkerLease.Readback
  elapsed : Nat := 0

def checkReply (tag : Digest) (s : Dispatch) (response : Outcome) : Fault :=
  if !s.auth then rejected else
  match response with
  | .deadline => deadline
  | .failed => rejected
  | .received bs => test (s.again && bs == prefixBytes tag)

theorem reply_iff (tag : Digest) (s : Dispatch) (response : Outcome) :
    checkReply tag s response = none ↔
    s.auth = true ∧ s.again = true ∧ response = .received (prefixBytes tag) := by
  cases response <;> cases ha : s.auth <;>
    simp [checkReply,ha,rejected,deadline,test]

def launch (s : Dispatch) (key gen : Nat) (verification : Fault) : List Check :=
  [("before",test (s.before.good key gen) persistence),
   ("permit",test (decide (s.active < 4)) full),
   ("subject",s.subject),("dispatch",none),
   ("after",test (s.after.good key gen) persistence),
   ("verify",verification),("clock",test (decide (s.elapsed < wall)) deadline)]

theorem launched {s : Dispatch} {key gen v} (ok : good (launch s key gen v)) :
    WorkerLease.ExactCopies s.before key gen ∧ s.active < 4 ∧ s.subject = none ∧
    WorkerLease.ExactCopies s.after key gen ∧ v = none ∧ s.elapsed < wall := by
  simpa [launch,good,test_ok (by decide : persistence ≠ none),
    test_ok (by decide : full ≠ none),test_ok (by decide : deadline ≠ none),
    WorkerLease.good_iff] using ok

theorem last_probe_wins {s : Dispatch} {key gen} (a : s.before.good key gen = true)
    (b : s.active < 4) (c : s.subject = none) (lost : s.after.good key gen = false)
    (v : Fault) (t : Trace) :
    visit (launch s key gen v) t =
      { events := ["before","permit","subject","dispatch","after"], error := persistence } := by
  simp [launch,visit,a,b,c,lost,test,persistence]

end WorkerStartup
