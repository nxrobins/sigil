import WorkerStream.Limits

namespace WorkerStream
open Functional.Wasm hiding Bytes Request header
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-- The operator fixes os, pin and program before dispatch. Obtaining
    truthful observations for these functions remains a host obligation. -/
structure Program where
  os : Platform
  pin : Digest
  hashImage : HashFrame
  build : Build
  compile : Bytes → Bytes → Option Capture
  invoke : Capture → Bytes → Nat → Grants → Option ToolAnswer

structure Run where
  image : Image
  setup : Setup
  request : Schedule
  response : Schedule
  exit : Wait

/-- Use the pure child transformation between the two streams.
    Its read and flush flags are the successful continuations. Actual
    input completion is required before handle and actual writer close
    plus EOF before a successful receive. Neither flag is caller data. -/
def core (p : Program) (u : Run) : Worker :=
  ⟨⟨p.build,restricted p.os u.setup,true,p.compile⟩,p.invoke,true⟩

def resume {α} (result : Result α) (next : α → Start) : Start :=
  match result with
  | .failed => .failed
  | .deadline => .deadline
  | .ok v => next v

def exchange (p : Program) (u : Run) (frame : Bytes) : Start :=
  if frame.length > 4330754 then .failed else
  resume (launch p.pin p.hashImage u.image) fun _ =>
    if !restricted p.os u.setup then .failed else
    resume (channel .request frame u.request) fun chunks =>
      match handle (core p u) (collect chunks) with
      | none => .failed
      | some out =>
        resume (channel .response out.response u.response)
          (returned p.os u.exit u.response)

theorem resumed {α} (z : Result α) (k : α → Start) (frame bs : Bytes) :
    Received frame (resume z k) bs ↔ ∃ a, z = .ok a ∧ Received frame (k a) bs := by
  cases z <;> simp [resume,Received]

/-- An explicit progress criterion. The schedules and the cleanup
    observations carry no caller-specified answer bytes. -/
structure Progress (p : Program) (u : Run) (frame response : Bytes) : Prop where
  image : Checked p.pin p.hashImage u.image
  limits : Installed p.os u.setup
  request : ∃ parts, Drained .request frame u.request parts
  responseParts : ∃ parts, Drained .response response u.response parts
  exit : Reaped p.os u.exit

variable {p : Program} {u : Run} {frame bs : Bytes}

theorem exchange_iff (p : Program) (u : Run) (frame bs : Bytes) :
    Received frame (exchange p u frame) bs ↔
    Progress p u frame bs ∧ ∃ out, handle (core p u) frame = some out ∧ out.response = bs := by
  constructor
  · intro got
    unfold exchange at got
    split at got
    · simp [Received] at got
    obtain ⟨⟨⟩,image,got⟩ := (resumed ..).mp got
    cases setup : restricted p.os u.setup with
    | false => simp [setup,Received] at got
    | true =>
      obtain ⟨xs,read,got⟩ := (resumed _ _ frame bs).mp (by simpa only [setup,
        Bool.not_true,Bool.false_eq_true,if_false] using got)
      rw [(faithful read).1] at got
      cases child : handle (core p u) frame with
      | none => simp [child,Received] at got
      | some out =>
        rw [child] at got
        obtain ⟨ys,write,got⟩ := (resumed ..).mp got
        obtain ⟨_,clean,rfl⟩ := (received_iff write ..).mp got
        exact ⟨⟨(launch_iff ..).mp image,(restricted_iff ..).mp setup,
          ⟨_,(channel_iff ..).mp read⟩,⟨_,(channel_iff ..).mp write⟩,clean⟩,out,rfl,rfl⟩
  · rintro ⟨⟨image,setup,⟨xs,read⟩,⟨ys,write⟩,clean⟩,out,child,rfl⟩
    have req := (channel_iff ..).mpr read
    have res := (channel_iff ..).mpr write
    have fits : frame.length ≤ 4330754 := (faithful req).2.1
    simp only [exchange,Nat.not_lt.mpr fits,if_false,(launch_iff ..).mpr image,resume,
      (restricted_iff ..).mpr setup,Bool.not_true,Bool.false_eq_true,req,(faithful req).1,
      child,res]
    exact (received_iff res ..).mpr ⟨fits,clean,rfl⟩

theorem real_bytes (got : Received frame (exchange p u frame) bs) :
    ∃ incoming outgoing out,
      channel .request frame u.request = .ok incoming ∧ collect incoming = frame ∧
      handle (core p u) (collect incoming) = some out ∧
      channel .response out.response u.response = .ok outgoing ∧
      collect outgoing = out.response ∧ collect outgoing = bs := by
  obtain ⟨⟨_,_,⟨xs,read⟩,⟨ys,write⟩,_⟩,out,child,rfl⟩ := (exchange_iff ..).mp got
  have a := (channel_iff ..).mpr read
  have b := (channel_iff ..).mpr write
  exact ⟨xs,ys,out,a,(faithful a).1,by rw [(faithful a).1]; exact child,b,
    (faithful b).1,(faithful b).1⟩
end WorkerStream
