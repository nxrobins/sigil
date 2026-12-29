import WorkerSend.Claim

namespace WorkerLaunch
open Functional.Wasm hiding Bytes Request header invoke
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue WorkerStream WorkerProcess
open WorkerStartup

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-- All samples are nanoseconds since the original invocation. A successful
    try_lock gets a second check while holding the token. -/
inductive FinalTry where
  | waiting
  | poisoned (before : Nat)
  | free (before after : Nat)

inductive Verdict where
  | pending | failed | late | acquired
deriving DecidableEq, Repr

def gap : Nat := 1000000

def finish (lo : Nat) : FinalTry → Verdict
  | .waiting => .pending
  | .poisoned t => if lo ≤ t ∧ wall ≤ t then .late else .failed
  | .free t u =>
    if t < lo ∨ u < t then .failed
    else if wall ≤ u then .late else .acquired

def check (lo : Nat) : List Nat → FinalTry → Verdict
  | [], last => finish lo last
  | t :: ts, last =>
    if t < lo then .failed else if wall ≤ t then .late else check (t + gap) ts last

/-- Independent condition on the sampled contention trace. -/
def ReadyAt (lo : Nat) : List Nat → Nat → Nat → Prop
  | [], t, u => lo ≤ t ∧ t ≤ u ∧ u < wall
  | x :: xs, t, u => lo ≤ x ∧ x < wall ∧ ReadyAt (x + gap) xs t u

theorem accepted_iff (lo xs last) :
    check lo xs last = .acquired ↔ ∃ t u, last = .free t u ∧ ReadyAt lo xs t u := by
  induction xs generalizing lo with
  | nil =>
    cases last <;> simp [check,finish,ReadyAt] <;> split_ifs <;> simp_all
    omega
  | cons t xs ih =>
    rw [check]
    split_ifs <;> simp [ih,ReadyAt] <;> grind

theorem spent {lo xs t u} (ok : ReadyAt lo xs t u) :
    lo + xs.length * gap ≤ t ∧ t ≤ u ∧ u < wall := by
  induction xs generalizing lo with
  | nil => simpa [ReadyAt] using ok
  | cons x xs ih =>
    obtain ⟨a,_,b⟩ := ok
    obtain ⟨h,k⟩ := ih b
    exact ⟨by rw [List.length_cons,Nat.add_mul,Nat.one_mul]; omega, k⟩

theorem bounded {lo xs last} (ok : check lo xs last = .acquired) :
    lo + xs.length * gap < wall ∧ xs.length < 10000 := by
  obtain ⟨_,_,_,h⟩ := (accepted_iff ..).mp ok
  have r := spent h
  unfold gap wall at *
  omega

/-- Until a free or poisoned observation, each failed attempt requires
    a full new millisecond. A pending prefix need not have a next event. -/
theorem pending_bound {lo : Nat} {xs : List Nat} (ok : check lo xs .waiting = .pending) :
    xs = [] ∨ lo + (xs.length-1) * gap < wall := by
  induction xs generalizing lo with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    rw [check] at ok
    split at ok
    · contradiction
    split at ok
    · contradiction
    right
    rcases ih ok with rfl | h
    · simp
      omega
    · rw [List.length_cons,Nat.add_sub_cancel]
      by_cases z : xs.length = 0
      · simp [z]; omega
      have eq : xs.length = xs.length-1+1 := by omega
      rw [eq,Nat.add_mul,Nat.one_mul]
      omega

theorem finite_prefix {lo : Nat} {xs : List Nat} (ok : check lo xs .waiting = .pending) :
    xs.length ≤ 10000 := by
  rcases pending_bound ok with rfl | h
  · decide
  unfold gap wall at h
  omega

theorem late_prefix (lo xs last) (h : wall ≤ lo) :
    check lo xs last ≠ .acquired := by
  intro ok
  have := (bounded ok).1
  omega

theorem poison_refused (lo xs t) : check lo xs (.poisoned t) ≠ .acquired := by
  simp [accepted_iff]

theorem expired_in_lock (lo xs t u) (h : wall ≤ u) :
    check lo xs (.free t u) ≠ .acquired := by
  intro ok
  obtain ⟨_,_,eq,H⟩ := (accepted_iff ..).mp ok
  cases eq
  exact Nat.not_lt.mpr h (spent H).2.2

theorem available (lo : Nat) (ok : lo < wall) :
    check lo [] (.free lo lo) = .acquired :=
  (accepted_iff ..).mpr ⟨_,_,rfl,le_rfl,le_rfl,ok⟩

end WorkerLaunch
