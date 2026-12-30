import WorkerRequest.Publication

namespace WorkerRequest
open Functional.Wasm hiding Bytes Request header
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply Deployment Catalogue

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-- The parent's observation has no field provided by an untrusted
    caller for a successful fresh comparison. The checked publication
    uses bytes as evidence throughout. -/
structure Session where
  worker : Worker
  random : Digest
  events : Start

def link (s : Session) : Link Bytes := ⟨s.worker.job.build.hash,id,s.random⟩

def inputFrame (d : Endpoint) (c : Call) (s : Session) : Bytes :=
  wire (packet d s.random (invocation c))

def parent (d : Endpoint) (s : Session) : Observation Bytes :=
  ⟨link s,s.events,some d.held⟩

def history (d : Endpoint) (c : Call) (s : Session) : Observation Bytes :=
  ⟨link s,s.events,(handle s.worker (inputFrame d c s)).bind fun out => snapshot out.capture⟩

/-- The OS transports a successful child's output to this parent for
    its exact request. No premise about the snapshot, correct answer,
    security result, success on a failed transport or hash injectivity. -/
def Transfer (d : Endpoint) (c : Call) (s : Session) : Prop :=
  ∀ bs, Received (inputFrame d c s) s.events bs →
    ∃ out, handle s.worker (inputFrame d c s) = some out ∧ out.response = bs

variable {d : Endpoint} {r : Binding.Record} {host : Bytes}
  {s : Session} {c : Call} {e : Conditions} {g : Grants}

theorem sent_exact (d : Endpoint) (c : Call) (s : Session) :
    sent d c (parent d s) = inputFrame d c s ∧ sent d c (history d c s) = inputFrame d c s :=
  ⟨rfl,rfl⟩

theorem history_fresh (bound : Bound d r host) (ready : Ready d c g e)
    (pipe : Transfer d c s) {bs} (got : Received (inputFrame d c s) s.events bs) :
    (history d c s).fresh = some d.held := by
  obtain ⟨out,ok,_⟩ := pipe bs got
  have start := (prepares ..).mpr ((handle_iff ..).mp ok).1
  have eq := recovered (w := s.worker) (random := s.random) bound (ready_terms bound ready) start
  simp [history,ok,eq.2.2.1]

/-- Discharge the worker reply model's freshness premise. This also
    covers every failed child and failed transport without a send. -/
theorem same_parent (bound : Bound d r host) (pipe : Transfer d c s) (g : Grants) (e : Conditions) :
    decideCall d c g e (history d c s) = decideCall d c g e (parent d s) := by
  by_cases started : Ready d c g e
  · have eq := erase_fresh (d := d) (c := c) (o := history d c s)
      (fun _ got => history_fresh bound started pipe got)
    exact congrArg (Admission.run d c g e) eq
  · unfold Ready at started
    unfold decideCall Admission.run
    cases first : beginCall d.frozen c g e with
    | some p => cases p; rfl
    | none =>
      cases second : prepare e with
      | none => exact False.elim (started ⟨first,second⟩)
      | some p => cases p; rfl

/-- Child rejection suffices for parent refusal. This direction needs
    no approval, valid binding, call readiness or expected answer. -/
theorem suppressed (pipe : Transfer d c s)
    (fail : handle s.worker (inputFrame d c s) = none) (g : Grants) (e : Conditions) :
    ∃ reason, (decideCall d c g e (parent d s)).decision = .refused reason := by
  apply WorkerReply.refused
  intro correct
  obtain ⟨out,ok,_⟩ := pipe _ correct.2.2
  rw [fail] at ok
  contradiction

/-- The digest comparison alone cannot supply this statement. The
    invocation in the exact successful child returns these same bytes
    and this same charge, under empty grants. -/
structure Completed (d : Endpoint) (r : Binding.Record) (c : Call)
    (s : Session) (a : Reply) (out : Receipt) : Prop where
  origin : handle s.worker (inputFrame d c s) = some out
  checks : Authorized s.worker.job (inputFrame d c s) out.packet out.capture
  operation : out.packet = packet d s.random (invocation c)
  record : out.capture.record = r
  certificate : out.capture.stable = some d.held.evidence
  emitted : out.capture.emitted = r.inner
  snapshotOK : snapshot out.capture = some d.held
  invoked : ∃ ans, s.worker.invoke out.capture c.input.toList c.budget [] = some ans ∧ ans.val = a
  response : out.response = reply (tag d c (parent d s)) a

theorem exact_child (bound : Bound d r host) (pipe : Transfer d c s) {a}
    (ok : (decideCall d c g e (parent d s)).decision = .returned a) :
    ∃ out, Completed d r c s a out := by
  obtain ⟨ready,exact,_⟩ := (accepted ..).mp ok
  obtain ⟨out,origin,wireEq⟩ := pipe _ exact.2.2
  have checks := ((handle_iff ..).mp origin).1
  obtain ⟨op,record,snap,_,_,_,emitted,cert⟩ :=
    recovered (random := s.random) (w := s.worker) bound (ready_terms bound ready)
      ((prepares ..).mpr checks)
  obtain ⟨ans,run,read,_⟩ := call_reply origin
    (show out.packet.op = .call c.budget c.input.toList by rw [op]; rfl)
  have decoded : decode (s.worker.job.build.hash (inputFrame d c s)) out.response = some a :=
    (decode_iff ..).mpr ⟨exact.2.1,wireEq⟩
  exact ⟨out,origin,checks,op,record,cert,emitted,snap,⟨ans,run,Option.some.inj
    (read.symm.trans decoded)⟩,wireEq⟩
end WorkerRequest
