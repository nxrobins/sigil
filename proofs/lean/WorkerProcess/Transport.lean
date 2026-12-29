import WorkerProcess.Poll

namespace WorkerProcess
open Functional.Wasm hiding Bytes Request header
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue WorkerStream

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-- No applicant-controlled success bit for the child. The observed
    poll schedule and cleanup operations determine the old Wait. -/
structure Path where
  image : Image
  setup : Setup
  request : Schedule
  response : Schedule
  flight : Flight

def Path.run (u : Path) : Run :=
  ⟨u.image,u.setup,u.request,u.response,u.flight.wait⟩

def Path.before (u : Path) : Run := {u.run with exit := immediate}

def idle (s : Outcome) : EndState := ⟨s,[],[],false⟩

/-- Factor the exit check out of the FIFO calculation. A successful
    placeholder exit lets us see the exact bytes present before polling.
    The final response is always recomputed with the real observations. -/
def io (p : Program) (u : Path) (frame : Bytes) :=
  transport frame (exchange p u.before frame)

def inspect (p : Program) (u : Path) (frame : Bytes) : EndState :=
  if frame.length > 4330754 then idle .failed else
  match WorkerStream.launch p.pin p.hashImage u.image with
  | .failed => idle .failed
  | .deadline => idle .deadline
  | .ok () => conclude p.os u.flight (io p u frame)

theorem unlaunched (p u frame)
    (h : frame.length > 4330754 ∨
      WorkerStream.launch p.pin p.hashImage u.image ≠ .ok ()) :
    (inspect p u frame).cleanup = [] ∧ (inspect p u frame).queries = [] := by
  unfold inspect
  split
  · exact ⟨rfl,rfl⟩
  · cases launched : WorkerStream.launch p.pin p.hashImage u.image <;> simp [idle]
    grind

theorem draining (os : Platform) (x : Flight) (buf : Bytes)
    (s : Schedule) (parts tail : List Attempt) :
    (conclude os x (drain buf ⟨parts,s.eofTime,s.eof,status os immediate⟩ tail)).outcome =
    drain buf ⟨parts,s.eofTime,s.eof,status os x.wait⟩ tail := by
  induction tail generalizing buf with
  | nil =>
    by_cases h : wall ≤ s.eofTime
    · simp [drain,h,conclude,abandon]
    cases eof : s.eof
    · simp [drain,h,conclude,abandon]
    have clean : complete buf (status os immediate).polls (status os immediate).finish =
        .received buf := (complete_iff ..).mpr ⟨(clean_iff ..).mpr (immediate_clean os),rfl⟩
    simp only [drain,h,if_false,if_true,clean,erased]
  | cons a rest ih =>
    simp only [drain]
    split_ifs <;> first | rfl | exact ih _

/-- The entire outcome agrees, including the distinction between a
    failed operation and an expired clock. Cleanup after a failed
    transport cannot turn it into success. -/
theorem same_outcome (p : Program) (u : Path) (frame : Bytes) :
    (inspect p u frame).outcome = transport frame (exchange p u.run frame) := by
  by_cases big : frame.length > 4330754
  · simp [inspect,transport,big,idle]
  simp only [inspect,io,transport,exchange,Path.before,Path.run,core,big,if_false]
  cases img : WorkerStream.launch p.pin p.hashImage u.image with
  | failed | deadline => rfl
  | ok v =>
    cases active : restricted p.os u.setup with
    | false => rfl
    | true =>
      simp only [resume,Bool.not_true,Bool.false_eq_true,if_false]
      cases fs : channel .request frame u.request with
      | failed | deadline => rfl
      | ok chunks =>
        simp only
        cases child : handle
          ⟨⟨p.build,true,true,p.compile⟩,p.invoke,true⟩ (collect chunks) with
        | none => rfl
        | some out =>
          simp only
          cases send : channel .response out.response u.response with
          | failed | deadline => rfl
          | ok parts => exact draining p.os u.flight [] u.response parts parts

theorem received (p : Program) (u : Path) (frame out : Bytes) :
    (inspect p u frame).outcome = .received out ↔
      Progress p u.run frame out ∧ ∃ receipt, handle (core p u.run) frame = some receipt ∧
        receipt.response = out := by
  rw [same_outcome,transport_iff,exchange_iff]

theorem clean_trace (os : Platform) (x : Flight) (bs : Bytes)
    (ok : Reaped os x.wait) :
    conclude os x (.received bs) =
    ⟨.received bs, (x.running.map (fun a => ⟨a.1,some false⟩)) ++ [⟨x.terminal,some true⟩],
      x.primary.query.trace ++ [.take,.signal x.primary.group,.wait (some true)],true⟩ := by
  obtain ⟨times,seen,last,group,_,zero,early⟩ := ok
  have valid : Accepted os x.primary :=
    ⟨eq_of_beq last,group,eq_of_beq zero⟩
  have passes := (success_iff os x.primary x.spare).mpr valid
  have ontime : x.elapsed < wall := early
  have reached : x.observed = true := seen
  have aux : ∀ ticks : List (Nat × Nat), (∀ t ∈ ticks.map Prod.snd, t < wall) →
      poll os x bs ticks =
      ⟨.received bs, (ticks.map (fun a => ⟨a.1,some false⟩)) ++ [⟨x.terminal,some true⟩],
      x.primary.query.trace ++ [.take,.signal x.primary.group,.wait (some true)],true⟩ := by
    intro ticks
    induction ticks with
    | nil =>
      intro _
      simp [poll,terminal,reached,passes,ontime,success_trace passes]
    | cons a rest ih =>
      obtain ⟨i,t⟩ := a
      intro good
      simp only [List.map_cons,List.forall_mem_cons] at good
      simp [poll,good.1,ih good.2,pending]
  exact aux x.running times

end WorkerProcess
