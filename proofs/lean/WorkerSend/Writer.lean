import WorkerRead.Claim

namespace WorkerSend
open Functional.Wasm hiding Bytes Request header invoke
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue WorkerStream WorkerProcess

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
open WorkerStartup

/-- Observations of Write at the application boundary, after the
    request has been checked. EINTR retries write_all. The separate
    final flush is attempted only once, including on EINTR. -/
inductive Event where
  | write (n : Nat)
  | interrupted
  | fault
  | flush (ok : Bool)
deriving DecidableEq

inductive Phase where
  | sending | failed | flushed
deriving DecidableEq

structure Writer where
  rest : Bytes
  accepted : Bytes := []
  phase : Phase := .sending
deriving DecidableEq

def start (b : Bytes) : Writer := {rest := b}

def fail (s : Writer) : Writer := {s with phase := .failed}

/-- Impossible observations also stop the writer. A pause is an
    unfinished prefix, never a successful flush. -/
def step (s : Writer) (e : Event) : Writer :=
  if s.phase ≠ .sending then s
  else match e with
    | .write n =>
      if n = 0 ∨ s.rest.length < n then fail s
      else ⟨s.rest.drop n,s.accepted ++ s.rest.take n,.sending⟩
    | .interrupted => if s.rest = [] then fail s else s
    | .fault => fail s
    | .flush ok => if s.rest = [] ∧ ok then {s with phase := .flushed} else fail s

def applyAll (s : Writer) : List Event → Writer
  | [] => s
  | e::es => applyAll (step s e) es

def send (b : Bytes) := applyAll (start b)

def Safe (s : Writer) (b : Bytes) :=
  s.accepted ++ s.rest = b ∧ (s.phase = .flushed → s.rest = [])

theorem initial (b) : Safe (start b) b := by simp [start,Safe]

theorem invariant_step (s : Writer) (b) (e) (ok : Safe s b) : Safe (step s e) b := by
  by_cases h : s.phase = .sending
  · cases e <;> simp only [step,h,ne_eq,not_true_eq_false,if_false] <;>
      (try split_ifs) <;> simp_all [Safe,fail]
  · simpa [step,h] using ok

theorem safe_run (s : Writer) (b) (xs) (h : Safe s b) : Safe (applyAll s xs) b := by
  induction xs generalizing s with
  | nil => exact h
  | cons e es ih => exact ih _ (invariant_step _ _ _ h)

theorem exact_run (b : Bytes) (es) :
    (send b es).accepted ++ (send b es).rest = b ∧
    ((send b es).phase = .flushed → (send b es).accepted = b) := by
  obtain ⟨same,rest⟩ := safe_run _ _ es (initial b)
  exact ⟨same,fun ok => by simpa [rest ok,send] using same⟩

theorem append (s : Writer) (xs ys) :
    applyAll s (xs ++ ys) = applyAll (applyAll s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons e es ih => exact ih _

theorem stopped (s : Writer) (xs) (h : s.phase ≠ .sending) : applyAll s xs = s := by
  induction xs with
  | nil => rfl
  | cons e es ih => simpa only [applyAll,step,if_pos h] using ih

theorem consumed_step (s : Writer) (e : Event) : s.accepted <+: (step s e).accepted := by
  cases e <;> simp only [step] <;> split_ifs <;> simp [fail]

theorem consumed (s : Writer) (xs) : s.accepted <+: (applyAll s xs).accepted := by
  induction xs generalizing s with
  | nil => exact List.prefix_rfl
  | cons e es ih => exact (consumed_step s e).trans (ih _)

theorem prefix_chain (b : Bytes) (xs ys) (h : xs <+: ys) :
    (send b xs).accepted <+: (send b ys).accepted ∧ (send b ys).accepted <+: b := by
  obtain ⟨zs,rfl⟩ := h
  refine ⟨?_,_,(exact_run ..).1⟩
  simp only [send,append]
  exact consumed ..

end WorkerSend
