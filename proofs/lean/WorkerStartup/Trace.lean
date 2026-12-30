import WorkerLease.Schedules

namespace WorkerStartup
open Functional.Wasm hiding Bytes Request header
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue WorkerStream

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-- The detail is confined to the private test. Only the public Reason
    crosses the call boundary. -/
structure Cause where
  code : Reason
  detail : String := "-"
deriving DecidableEq

abbrev Fault := Option Cause
def rejected : Fault := some ⟨.rejected,"-"⟩
def unsupported : Fault := some ⟨.unsupported,"-"⟩
def unmet : Fault := some ⟨.assumptions,"-"⟩
def unproved : Fault := some ⟨.unproved,"-"⟩
def persistence : Fault := some ⟨.assumptions,"persistence"⟩
def full : Fault := some ⟨.assumptions,"busy"⟩
def deadline : Fault := some ⟨.assumptions,"deadline"⟩

abbrev Check := String × Fault
def test (b : Bool) (failure : Fault := rejected) : Fault :=
  if b then none else failure

/-- Reserved records acknowledgement of BOTH writes and readback.
    A false reserved bit says nothing about possible partial writes.
    Published means the slot existed, even if no handle escaped. -/
structure Trace where
  events : List String
  error : Fault := none
  reserved : Bool := false
  published : Bool := false
deriving DecidableEq

def good : List Check → Prop
  | [] => True
  | (_,f) :: rest => f = none ∧ good rest

def visit : List Check → Trace → Trace
  | [], t => t
  | (name, some c) :: _, _ => {events := [name], error := some c}
  | (name, none) :: rest, t =>
    let s := visit rest t
    {s with events := name :: s.events}

theorem visit_iff (xs : List Check) (t : Trace) :
    (visit xs t).error = none ↔ good xs ∧ t.error = none := by
  induction xs with
  | nil => simp [visit,good]
  | cons h _ ih =>
    rcases h with ⟨n,_|c⟩ <;> simp [visit,good,ih]

theorem visit_ok {xs : List Check} (pass : good xs) (t : Trace) :
    visit xs t = { t with events := xs.map Prod.fst ++ t.events } := by
  induction xs with
  | nil => rfl
  | cons h _ ih =>
    rcases h with ⟨n,f⟩
    obtain ⟨rfl,tail⟩ := pass
    simp [visit,ih tail]

theorem stopped {xs : List Check} (bad : ¬good xs) (t u : Trace) :
    visit xs t = visit xs u ∧ (visit xs t).reserved = false ∧
      (visit xs t).published = false := by
  induction xs with
  | nil => exact (bad trivial).elim
  | cons h _ ih =>
    rcases h with ⟨n,_|c⟩
    · obtain ⟨same,r,p⟩ := ih (fun pass => bad ⟨rfl,pass⟩)
      simp only [visit,same.symm,r,p,and_self]
    · exact ⟨rfl,rfl,rfl⟩

/-- Successful checks expose the next stage. Any error stops at its exact
    position regardless of observations supplied for later checks. -/
theorem cutoff {xs : List Check} (pass : good xs) (label : String) (c : Cause)
    (rest : List Check) (t : Trace) :
    visit (xs ++ (label,some c) :: rest) t =
      {events := xs.map Prod.fst ++ [label], error := some c} := by
  induction xs with
  | nil => rfl
  | cons h _ ih =>
    rcases h with ⟨n,f⟩
    obtain ⟨rfl,tail⟩ := pass
    simp [visit,ih tail]

theorem test_ok {f : Fault} (bad : f ≠ none) (b : Bool) :
    test b f = none ↔ b = true := by
  cases b <;> simp [test,bad]

end WorkerStartup
