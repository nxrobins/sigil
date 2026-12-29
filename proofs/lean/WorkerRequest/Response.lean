import WorkerRequest.Child

namespace WorkerRequest
open Functional.Wasm hiding Bytes Request header
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply Deployment Catalogue

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-- A successful launcher returns a bounded tool result. Actual
    execution and the state and meter checks in invoke remain trusted.
    No output or charge equality with the contract is assumed here. -/
abbrev ToolAnswer := { a : Reply // valid a }

structure Worker where
  job : Job
  invoke : Capture → Bytes → Nat → Grants → Option ToolAnswer
  flushed : Bool

/-- Only the response bytes leave the child. The remaining fields
    describe how the bytes were produced. -/
structure Receipt where
  packet : Packet
  capture : Capture
  response : Bytes

def emit (w : Worker) (xs : Bytes) (x : Packet) (f : Capture) : Option Bytes :=
  let digest := w.job.build.hash xs
  match x.op with
  | .install => some (prefixBytes digest)
  | .call budget input => (w.invoke f input budget []).map (fun a => reply digest a.val)

def handle (w : Worker) (xs : Bytes) : Option Receipt := do
  let (x,f) ← prepareChild w.job xs
  let response ← emit w xs x f
  if w.flushed then some ⟨x,f,response⟩ else none

theorem handle_iff (w : Worker) (xs : Bytes) (out : Receipt) :
    handle w xs = some out ↔
      Authorized w.job xs out.packet out.capture ∧
      emit w xs out.packet out.capture = some out.response ∧ w.flushed = true := by
  unfold handle
  constructor
  · intro h
    obtain ⟨⟨x,f⟩,ready,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨answer,done,res⟩ := Option.bind_eq_some_iff.mp h
    split at res
    · cases res
      exact ⟨(prepares ..).mp ready,done,by assumption⟩
    · contradiction
  · rintro ⟨ok,emitOk,written⟩
    simp [(prepares ..).mpr ok,emitOk,written]

theorem install_reply {w : Worker} {xs : Bytes} {out : Receipt}
    (ok : handle w xs = some out) (op : out.packet.op = .install) :
    installed (w.job.build.hash xs) out.response ∧
    ∀ tag a, decode tag out.response ≠ some a := by
  have done := ((handle_iff ..).mp ok).2.1
  simp [emit,op] at done
  have ack := (WorkerReply.install_iff ..).mpr done.symm
  exact ⟨ack,fun tag a read => (distinct tag _ _ a read).1 ack⟩

theorem call_reply {w : Worker} {xs : Bytes} {out : Receipt} {budget input}
    (ok : handle w xs = some out) (op : out.packet.op = .call budget input) :
    ∃ a, w.invoke out.capture input budget [] = some a ∧
      decode (w.job.build.hash xs) out.response = some a.val ∧
      out.response.length ≤ 4148 ∧ ∀ tag, ¬installed tag out.response := by
  have done := ((handle_iff ..).mp ok).2.1
  rw [emit,op] at done
  obtain ⟨a,actual,eq⟩ := Option.map_eq_some_iff.mp done
  have read := (decode_iff _ out.response a.val).mpr ⟨a.property,eq.symm⟩
  exact ⟨a,actual,read,(distinct _ (w.job.build.hash xs) _ _ read).2,
    fun tag => (distinct _ tag _ _ read).1⟩

/-- This is the projection of a freshly checked capture. The evidence
    type is the exact stable v9 encoding. -/
def snapshot (f : Capture) : Option (Snapshot Bytes) :=
  f.stable.map fun cert => ⟨f.record.encode,f.record.sections,9,cert⟩

theorem snapshot_exact {w : Worker} {xs : Bytes} {out : Receipt} (ok : handle w xs = some out) :
    snapshot out.capture =
      some ⟨out.packet.record,out.capture.record.sections,9,out.packet.cert⟩ := by
  have ready := ((handle_iff ..).mp ok).1
  simp [snapshot,ready.record,ready.certificate]

theorem no_response {w : Worker} {xs : Bytes} (refusal : prepareChild w.job xs = none) :
    handle w xs = none := by simp [handle,refusal]
end WorkerRequest
