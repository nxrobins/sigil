import WorkerProcess.Cleanup

namespace WorkerProcess
open Functional.Wasm hiding Bytes Request header
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue WorkerStream

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-- A finite schedule. Running observations carry the interrupt count
    and the time checked just after each pending result. The terminal
    non-interrupt poll either sees exit or reports an IO error. -/
structure Flight where
  running : List (Nat × Nat) := []
  terminal : Nat := 0
  observed : Bool := true
  primary : Attempted := {}
  spare : Attempted := {}
  elapsed : Nat := 0

structure EndState where
  outcome : Outcome
  queries : List Query
  cleanup : List Event
  clock : Bool

def abandon (os : Platform) (x : Flight) (saved : Outcome) : EndState :=
  ⟨saved,[],dropped os x.primary,false⟩

def terminal (os : Platform) (x : Flight) (bs : Bytes) : EndState :=
  if x.observed then
    let done := explicit os x.primary x.spare
    let final := if x.elapsed < wall then Outcome.received bs else .deadline
    ⟨if done.ok then final else .failed,[⟨x.terminal,some true⟩],done.trace,done.ok⟩
  else
    {abandon os x .failed with queries := [⟨x.terminal,none⟩]}

def pending (n : Nat) (tail : EndState) : EndState :=
  {tail with queries := ⟨n,some false⟩ :: tail.queries}

def poll (os : Platform) (x : Flight) (bs : Bytes) : List (Nat × Nat) → EndState
  | [] => terminal os x bs
  | (n,t) :: rest =>
    if t < wall then pending n (poll os x bs rest)
    else pending n (abandon os x .deadline)

/-- Entry after a successful spawn. Only EOF with a complete candidate
    response reaches polling. A request or response error never does. -/
def conclude (os : Platform) (x : Flight) : Outcome → EndState
  | .failed => abandon os x .failed
  | .deadline => abandon os x .deadline
  | .received bs => poll os x bs x.running

def Flight.wait (x : Flight) : Wait :=
  ⟨x.running.map Prod.snd,x.observed,x.primary.query.exited == some true,
   x.primary.group,x.primary.waited.isSome,x.primary.waited == some true,x.elapsed⟩

theorem prior_error (os : Platform) (x : Flight) :
    conclude os x .failed = ⟨.failed,[],dropped os x.primary,false⟩ ∧
    conclude os x .deadline = ⟨.deadline,[],dropped os x.primary,false⟩ := ⟨rfl,rfl⟩

theorem poll_error (os : Platform) (x : Flight) (bs) (h : x.observed = false) :
    terminal os x bs = ⟨.failed,[⟨x.terminal,none⟩],dropped os x.primary,false⟩ := by
  simp [terminal,h,abandon]

theorem first_late (os : Platform) (x : Flight) (bs) (before after : List (Nat × Nat)) (n t : Nat)
    (ok : ∀ a ∈ before, a.2 < wall) (late : wall ≤ t) :
    poll os x bs (before ++ (n,t) :: after) =
    ⟨.deadline,(before ++ [(n,t)]).map (fun a => ⟨a.1,some false⟩),
      dropped os x.primary,false⟩ := by
  induction before with
  | nil => simp [poll,Nat.not_lt.mpr late,pending,abandon]
  | cons a tail ih =>
    obtain ⟨i,s⟩ := a
    have early : s < wall := ok (i,s) (by simp)
    simp [poll,early,ih (fun b hb => ok b (by simp [hb])),pending]

theorem explicit_error (os : Platform) (x : Flight) (bs) (seen : x.observed = true)
    (h : ¬Accepted os x.primary) :
    (terminal os x bs).outcome = .failed ∧ (terminal os x bs).clock = false := by
  have bad : (explicit os x.primary x.spare).ok = false := by
    exact Bool.eq_false_iff.mpr (fun yes => h ((success_iff ..).mp yes))
  simp [terminal,seen,bad]

theorem projection (os : Platform) (x : Flight) :
    (status os x.wait).finish =
      if x.observed && (explicit os x.primary x.spare).ok then some (true,x.elapsed) else none := by
  have same : (x.wait.finishExit && groupOK os x.wait && x.wait.waited && x.wait.exitZero) =
        (explicit os x.primary x.spare).ok := by
    apply Bool.eq_iff_iff.mpr
    rw [success_iff]
    cases g : x.primary.group <;> simp [Flight.wait,groupOK,Accepted,g] <;> grind
  simp only [status,Bool.and_assoc] at *
  rw [same]
  rfl

theorem terminal_eq (os : Platform) (x : Flight) (bs) :
    (terminal os x bs).outcome = complete bs [] (status os x.wait).finish := by
  rw [projection]
  cases h : x.observed <;> cases s : (explicit os x.primary x.spare).ok <;>
    simp [terminal,h,s,complete,abandon]

theorem poll_eq (os : Platform) (x : Flight) (bs ticks) :
    (poll os x bs ticks).outcome =
      complete bs (ticks.map Prod.snd) (status os x.wait).finish := by
  induction ticks with
  | nil => exact terminal_eq os x bs
  | cons a _ ih =>
    obtain ⟨i,t⟩ := a
    by_cases h : t < wall <;> simp [poll,h,pending,abandon,complete,ih]

theorem erased (os : Platform) (x : Flight) (bs) :
    (conclude os x (.received bs)).outcome =
      complete bs (status os x.wait).polls (status os x.wait).finish :=
  poll_eq os x bs x.running

theorem complete_exit (os : Platform) (x : Flight) (bs out) :
    (conclude os x (.received bs)).outcome = .received out ↔
      Reaped os x.wait ∧ out = bs := by
  rw [erased,complete_iff]
  exact and_congr (clean_iff os x.wait) Iff.rfl

theorem checked_clock (os : Platform) (x : Flight) (bs) (early : ∀ a ∈ x.running, a.2 < wall) :
    (conclude os x (.received bs)).clock = true ↔
      x.observed = true ∧ Accepted os x.primary := by
  suffices ∀ ticks : List (Nat × Nat), (∀ a ∈ ticks, a.2 < wall) → ((poll os x bs ticks).clock = true ↔
      x.observed = true ∧ Accepted os x.primary) from this _ early
  intro ticks
  induction ticks with
  | nil =>
    intro _
    cases seen : x.observed <;> simp [poll,terminal,seen,success_iff,abandon]
  | cons a _ ih =>
    intro ok
    cases a
    rw [poll,if_pos (ok _ List.mem_cons_self)]
    exact ih (fun _ h => ok _ (List.mem_cons_of_mem _ h))

end WorkerProcess
