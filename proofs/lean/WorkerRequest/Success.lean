import WorkerRequest.Decision

namespace WorkerRequest
open Functional.Wasm hiding Bytes Request header
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply Deployment Catalogue

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-- Healthy service assumptions apply at each call. The launcher
    contract for the guest is supplied separately from these checks. -/
def captured (d : Endpoint) (r : Binding.Record) : Capture :=
  ⟨r,some d.held.evidence,r.inner,true⟩

structure Available (w : Worker) (d : Endpoint) (r : Binding.Record) : Prop where
  limits : w.job.restricted = true
  readOK : w.job.readComplete = true
  profile : w.job.build.supported = true
  proof : w.job.build.proof = w.job.build.pinned
  digests : d.frozen.digests = seals w.job.build d.held.record
  compiled : w.job.compile d.frozen.name d.frozen.text = some (captured d r)
  written : w.flushed = true

variable {d : Endpoint} {r : Binding.Record} {host : Bytes} {w : Worker}
  {s : Session} {c : Call} {e : Conditions} {g : Grants}

theorem authorized (bound : Bound d r host) (healthy : Available w d r)
    (random : Digest) {op} (terms : Terms d.frozen.policy op) :
    Authorized w.job (wire (packet d random op)) (packet d random op) (captured d r) :=
  ⟨healthy.limits,healthy.readOK,exact_packet bound terms,rfl,healthy.profile,healthy.proof,
    healthy.digests,healthy.compiled,bound.certified.exactBytes.symm,rfl,
    bound.certified.guest,rfl,rfl⟩

theorem installs (bound : Bound d r host) (healthy : Available w d r) (random : Digest) :
    let x := packet d random .install
    handle w (wire x) = some ⟨x,captured d r,prefixBytes (w.job.build.hash (wire x))⟩ :=
  (handle_iff ..).mpr ⟨authorized bound healthy _ trivial,rfl,healthy.written⟩

theorem emits (bound : Bound d r host) (healthy : Available s.worker d r)
    (ready : Ready d c g e) {ans : ToolAnswer}
    (actual : s.worker.invoke (captured d r) c.input.toList c.budget [] = some ans) :
    handle s.worker (inputFrame d c s) =
      some ⟨packet d s.random (invocation c),captured d r,reply (tag d c (parent d s)) ans.val⟩ := by
  refine (handle_iff ..).mpr ⟨authorized bound healthy _ (ready_terms bound ready),?_,healthy.written⟩
  simp only [emit,packet,invocation,actual,Option.map_some]
  rfl

/-- For a ready parent, successful capture, exact guest reply and clean
    receive suffice. No preclassified snapshot is an input to this proof. -/
theorem receives (bound : Bound d r host) (healthy : Available s.worker d r)
    (ready : Ready d c g e)
    (rest : e.recheck = none ∧ e.signatureAgain = true ∧ e.finalLease = true ∧ e.onTime = true)
    {ans : ToolAnswer}
    (actual : s.worker.invoke (captured d r) c.input.toList c.budget [] = some ans)
    (correct : ans.val = expectedReply d.frozen c)
    (got : Received (inputFrame d c s) s.events (reply (tag d c (parent d s)) ans.val)) :
    Transfer d c s ∧
    (decideCall d c g e (history d c s)).decision = .returned ans.val := by
  have produced := emits bound healthy ready actual
  have pipe : Transfer d c s := by
    intro bs observed
    have a := (transport_iff ..).mpr got
    have b := (transport_iff ..).mpr observed
    exact ⟨_,produced,Outcome.received.inj (a.symm.trans b)⟩
  rw [same_parent bound pipe]
  exact ⟨pipe,(decision_iff bound pipe _).mpr
    ⟨ready,rest.1,rest.2.1,rest.2.2.1,correct,rest.2.2.2,_,ans,produced,got,actual,rfl⟩⟩
end WorkerRequest
