import WorkerProcess.Claim

namespace WorkerRead
open Functional.Wasm hiding Bytes Request header invoke
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue WorkerStream WorkerProcess

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-- Classification of a read at the Retry boundary. The clock is
    sampled *before* the attempted syscall. A late sample ignores the
    reported operation. EOF and fatal errors have their own final check. -/
inductive Part where
  | interrupted
  | blocked
  | data (head : UInt8) (tail : Bytes)
deriving DecidableEq

structure Read where
  elapsed : Nat
  part : Part

def Read.attempt (r : Read) : Attempt :=
  ⟨r.elapsed,match r.part with
    | .data x xs => x::xs
    | _ => []⟩

structure Counts where
  chunks : Nat := 0
  interrupts : Nat := 0
  sleeps : Nat := 0
deriving DecidableEq

def tick (c : Counts) : Part → Counts
  | .data .. => {c with chunks := c.chunks + 1}
  | .interrupted => {c with interrupts := c.interrupts + 1}
  | .blocked => {c with sleeps := c.sleeps + 1}

def Counts.total (c : Counts) := c.chunks + c.interrupts + c.sleeps

def tally (c : Counts) : List Read → Counts
  | [] => c
  | r::rs => tally (tick c r.part) rs

theorem total_tally (c : Counts) (rs : List Read) :
    (tally c rs).total = c.total + rs.length := by
  induction rs generalizing c with
  | nil => rfl
  | cons r rs ih =>
    rw [tally,ih]
    cases r.part <;> simp [Counts.total,tick] <;> omega

inductive Stop where
  | waiting | eof | timeout | fault | overflow
deriving DecidableEq

/-- The saved bytes are mathematical state of the parent. The diagnostic
    projection below does not include bytes. A sentinel consumes at most
    the 4,149th byte, even for a nonsensical oversized sample. -/
structure Snapshot where
  buf : Bytes := []
  counts : Counts := {}
  reason : Stop := .waiting
deriving DecidableEq

def step (s : Snapshot) (r : Read) : Snapshot :=
  if s.reason ≠ .waiting then s
  else if wall ≤ r.elapsed then {s with reason := .timeout}
  else
    let b := s.buf ++ r.attempt.bytes
    let c := tick s.counts r.part
    if b.length > 4148 then ⟨b.take 4149,c,.overflow⟩ else ⟨b,c,.waiting⟩

def scan (s : Snapshot) : List Read → Snapshot
  | [] => s
  | r::rs => scan (step s r) rs

def stop (s : Snapshot) (t : Nat) (eof : Bool) : Snapshot :=
  if s.reason ≠ .waiting then s else
  {s with reason := if wall ≤ t then .timeout else if eof then .eof else .fault}

structure Record where
  reads : List Read
  lastCheck : Nat
  eof : Bool

def Record.snapshot (r : Record) : Snapshot :=
  stop (scan {} r.reads) r.lastCheck r.eof

def bytesOf (rs : List Read) : Bytes := collect (rs.map Read.attempt)

def ahead (rs : List Read) : Prop := ∀ r ∈ rs, r.elapsed < wall

theorem scan_append (xs ys : List Read) (s : Snapshot) :
    scan s (xs ++ ys) = scan (scan s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons r xs ih => exact ih (step s r)

theorem frozen {s : Snapshot} (done : s.reason ≠ .waiting) (rs : List Read) :
    scan s rs = s := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simpa only [scan,step,if_pos done] using ih

theorem prefix_failure (xs ys : List Read) (t : Nat) (eof : Bool)
    (h : (scan {} xs).reason ≠ .waiting) :
    (Record.mk (xs++ys) t eof).snapshot = scan {} xs := by
  simp [Record.snapshot,scan_append,frozen h,stop,h]

def Safe (s : Snapshot) : Prop :=
  if s.reason = .overflow then s.buf.length = 4149 else s.buf.length ≤ 4148

theorem safe_step {s : Snapshot} (ok : Safe s) (r : Read) : Safe (step s r) := by
  by_cases init : s.reason = .waiting
  · simp only [Safe,init,reduceCtorEq,if_false] at ok
    unfold step
    simp only [init,ne_eq,not_true_eq_false,if_false]
    split_ifs <;> simp_all [Safe]
    omega
  · simpa [step,init] using ok

theorem safe_scan {s : Snapshot} (ok : Safe s) (xs : List Read) : Safe (scan s xs) := by
  induction xs generalizing s with
  | nil => exact ok
  | cons r rs ih => exact ih (safe_step ok r)

theorem bounded (r : Record) : Safe r.snapshot := by
  have h := safe_scan (s := {}) (by simp [Safe] : Safe {}) r.reads
  generalize hx : scan {} r.reads = s at h
  rw [Record.snapshot,hx]
  by_cases init : s.reason = .waiting
  · simp only [Safe,init,reduceCtorEq,if_false] at h
    simp [Safe,stop,init,h]; split_ifs <;> simp_all
  · simpa [stop,init] using h

end WorkerRead
