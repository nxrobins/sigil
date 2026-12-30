import WorkerProcess.Transport

namespace WorkerProcess
open Functional.Wasm hiding Bytes Request header
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue WorkerStream

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-- There is at most one take even on early returns, in the presence of
    poll timeouts or after a failed waitid in an explicit finish. -/
theorem bounded_cleanup (os : Platform) (x : Flight) (prior : Outcome) :
    (conclude os x prior).cleanup.count .take ≤ 1 := by
  have dropBound : (dropped os x.primary).count .take ≤ 1 := by
    simp [dropped,finish_count]
    cases (finish os x.primary).taken <;> decide
  cases prior with
  | failed | deadline => exact dropBound
  | received bs =>
    suffices ∀ ticks, (poll os x bs ticks).cleanup.count .take ≤ 1 from this _
    intro ticks
    induction ticks with
    | nil =>
      cases h : x.observed
      · rw [poll,poll_error _ _ _ h]
        exact dropBound
      · rw [poll]
        simpa [terminal,h] using (at_most_once os x.primary x.spare).2
    | cons a _ ih =>
      cases a
      rw [poll]
      split
      · exact ih
      · exact dropBound

theorem single_take (p : Program) (u : Path) (frame : Bytes) :
    (inspect p u frame).cleanup.count .take ≤ 1 := by
  unfold inspect
  split
  · simp [idle]
  · cases WorkerStream.launch p.pin p.hashImage u.image with
    | failed | deadline => simp [idle]
    | ok => exact bounded_cleanup ..

/-- A real child may close the socket without a valid reply. EOF by
    itself never authorizes response bytes. A failed wait, signal or
    nonzero exit can still be preceded by a poll timeout. -/
theorem no_zero_exit {os : Platform} {x : Flight} (bs : Bytes)
    (bad : x.primary.waited ≠ some true) :
    (conclude os x (.received bs)).outcome = .failed ∨
    (conclude os x (.received bs)).outcome = .deadline := by
  cases eq : (conclude os x (.received bs)).outcome with
  | failed => exact .inl rfl
  | deadline => exact .inr rfl
  | received data =>
    have h := ((complete_exit ..).mp eq).1.2.2.2.2.2.1
    exact (bad (eq_of_beq h)).elim

def confirmed (_os : Platform) (x : Flight) (bs : Bytes) : EndState :=
  ⟨.received bs,(x.running.map (fun a => ⟨a.1,some false⟩)) ++ [⟨x.terminal,some true⟩],
   x.primary.query.trace ++ [.take,.signal x.primary.group,.wait (some true)],true⟩

def FinishedProcess (p : Program) (u : Path) (frame bs : Bytes) : Prop :=
  Reaped p.os u.flight.wait ∧ Accepted p.os u.flight.primary ∧
    (inspect p u frame).cleanup.count .take = 1 ∧
    inspect p u frame = confirmed p.os u.flight bs

theorem confirmed_iff (p u frame bs) :
    FinishedProcess p u frame bs ↔ Received frame (exchange p u.run frame) bs := by
  rw [← transport_iff,← same_outcome]
  constructor
  · rintro ⟨_,_,_,eq⟩
    rw [eq]
    rfl
  · intro got
    have done := ((received ..).mp got).1
    have clean : Reaped p.os u.flight.wait := done.exit
    have valid : Accepted p.os u.flight.primary :=
      ⟨eq_of_beq clean.2.2.1,clean.2.2.2.1,eq_of_beq clean.2.2.2.2.2.1⟩
    have fit := (faithful ((channel_iff ..).mpr done.request.choose_spec)).2.1
    change frame.length ≤ 4330754 at fit
    have ready : inspect p u frame = conclude p.os u.flight (io p u frame) := by
      have checked : WorkerStream.launch p.pin p.hashImage u.image = .ok () :=
        (launch_iff ..).mpr done.image
      simp [inspect,Nat.not_lt.mpr fit,checked]
    rw [ready] at got
    cases a : io p u frame with
    | failed | deadline => rw [a] at got; contradiction
    | received out =>
      rw [a] at got
      obtain rfl := ((complete_exit ..).mp got).2
      have eq : inspect p u frame = confirmed p.os u.flight bs := by
        rw [ready,a]
        exact clean_trace _ _ _ clean
      exact ⟨clean,valid,by simp [eq,confirmed,List.count_append,query_empty],eq⟩

/-- Every successful coarse exit observation is representable. No
    healthy case is lost by using the detailed model. -/
def expand (u : Run) : Path :=
  ⟨u.image,u.setup,u.request,u.response,
    { running := u.exit.polls.map (fun n => (0,n))
      observed := u.exit.pollExit
      primary := {query := ⟨0,some u.exit.finishExit⟩,group := u.exit.group, waited := if u.exit.waited then some u.exit.exitZero else none}
      elapsed := u.exit.elapsed }⟩

theorem expand_clean {os : Platform} {u : Run} (h : Reaped os u.exit) :
    (expand u).run = u := by
  obtain ⟨_,_,_,_,w,_,_⟩ := h
  cases u with
  | mk im env req reply exit =>
    cases exit
    simp at w
    subst_vars
    simp [expand,Path.run,Flight.wait,Function.comp_def]

end WorkerProcess
