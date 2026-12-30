import WorkerStream.Queue

namespace WorkerStream
open Functional.Wasm hiding Bytes Request header
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-- A request half-close denotes successful shutdown(Write). A response
    close means all writes, flush and release of the writer. EOF belongs
    to the reader and requires both closure and an empty FIFO. -/
structure Schedule where
  actions : List Action
  eofTime : Nat
  eof : Bool := true

def finishRead (m : Mode) (q : Queue) (s : Schedule) : Result (List Attempt) :=
  if m = .response ∧ wall ≤ s.eofTime then .deadline
  else if s.eof = true ∧ q.closed = true ∧ q.pending = [] then .ok q.parts
  else .failed

def channel (m : Mode) (input : Bytes) (s : Schedule) : Result (List Attempt) :=
  match play m {source := input} s.actions with
  | .failed => .failed
  | .deadline => .deadline
  | .ok q => finishRead m q s

def Drained (m : Mode) (input : Bytes) (s : Schedule) (parts : List Attempt) : Prop :=
  s.eof = true ∧ (m = .response → s.eofTime < wall) ∧
    play m {source := input} s.actions = .ok ⟨[],[],parts,true⟩

theorem channel_iff (m : Mode) (input : Bytes) (s : Schedule) (parts : List Attempt) :
    channel m input s = .ok parts ↔ Drained m input s parts := by
  constructor
  · intro got
    unfold channel at got
    cases h : play m {source := input} s.actions with
    | failed | deadline => rw [h] at got; contradiction
    | ok q =>
      rw [h] at got
      change finishRead m q s = .ok parts at got
      unfold finishRead at got
      split_ifs at got with late done
      cases got
      have src := (invariant h (start_sound ..) rfl).1.1 done.2.1
      refine ⟨done.1,fun eq => Nat.lt_of_not_ge (fun bad => late ⟨eq,bad⟩),?_⟩
      rw [h]
      congr 1
      exact Queue.mk.injEq .. |>.mpr ⟨src,done.2.2,rfl,done.2.1⟩
  · rintro ⟨eof,early,h⟩
    have ok : ¬(m = .response ∧ wall ≤ s.eofTime) := fun bad =>
      Nat.not_le.mpr (early bad.1) bad.2
    simp [channel,h,finishRead,ok,eof]

theorem faithful {m input s parts} (h : channel m input s = .ok parts) :
    collect parts = input ∧ input.length ≤ limit m ∧ s.eof = true ∧
    (m = .response → s.eofTime < wall ∧ ∀ a ∈ parts, a.elapsed < wall) := by
  obtain ⟨eof,early,full⟩ := (channel_iff ..).mp h
  obtain ⟨⟨_,size,times⟩,exact⟩ := invariant full (start_sound ..) (xs := input) (by
    simp [content,buffer,collect])
  have eq : collect parts = input := by simpa [content,buffer] using exact
  exact ⟨eq,eq ▸ size,eof,fun m' => ⟨early m',times m'⟩⟩

/-- No ability to set the input or the collected bytes by guessing
    packet boundaries, timings or retries. -/
theorem segmentation {m input s₁ s₂ a b}
    (x : channel m input s₁ = .ok a) (y : channel m input s₂ = .ok b) :
    collect a = collect b := (faithful x).1.trans (faithful y).1.symm

def direct (xs : Bytes) : Schedule :=
  ⟨if xs.isEmpty then [.closeWrite]
    else [.write xs.length 0,.closeWrite,.read xs.length 0],0,true⟩

theorem attainable (m : Mode) (input : Bytes) (fits : input.length ≤ limit m) :
    ∃ parts, channel m input (direct input) = .ok parts := by
  have early : 0 < wall := by decide
  cases input with
  | nil => exact ⟨[],by simp [channel,play,attempt,direct,finishRead,Nat.not_le.mpr early]⟩
  | cons x xs =>
    refine ⟨[⟨0,x::xs⟩],?_⟩
    have size : ¬limit m < xs.length + 1 := Nat.not_lt.mpr fits
    simp [direct,channel,play,attempt,buffer,collect,finishRead,Nat.not_le.mpr early,size]
end WorkerStream
