import WorkerRequest.Response

namespace WorkerRequest
open Functional.Wasm hiding Bytes Request header
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply Deployment Catalogue

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

abbrev Endpoint := Publication Bytes

/-- The signed parent holds the original record, all execution sections,
    and the stable v9 bytes. Bounds and syntax come from installation. -/
structure Bound (d : Endpoint) (r : Binding.Record) (host : Bytes) : Prop where
  certified : Binding.Certified d.frozen.policy.required d.held.record host r
  name : d.frozen.name = r.name
  text : d.frozen.text = r.text
  parts : d.held.sections = r.sections
  version : d.held.version = 9
  valid : d.frozen.Valid
  nameSize : d.frozen.name.length ≤ 1024
  textSize : d.frozen.text.length ≤ 65536
  certSize : d.held.evidence.length ≤ 65536
  wellFormed : SubjectOK d.frozen.name d.frozen.text d.held.record d.held.evidence

def packet (d : Endpoint) (random : Digest) (op : Op) : Packet :=
  ⟨random,d.frozen,d.held.record,d.held.evidence,op⟩

def invocation (c : Call) : Op := .call c.budget c.input.toList

variable {d : Endpoint} {r : Binding.Record} {host : Bytes} {random : Digest}
  {c : Call} {e : Conditions} {g : Grants} {w : Worker} {x : Packet} {f : Capture}

theorem approved_subject (bound : Bound d r host) : approved d := by
  exact ⟨bound.valid,bound.version,by rw [bound.parts]; exact bound.certified.guest⟩

theorem record_size (bound : Bound d r host) : d.held.record.length ≤ 4194304 := by
  rw [← bound.certified.exactBytes]
  exact bound.certified.fits

theorem exact_packet (bound : Bound d r host) {op} (terms : Terms d.frozen.policy op) :
    Good (packet d random op) :=
  ⟨bound.valid,bound.nameSize,bound.textSize,record_size bound,bound.certSize,bound.wellFormed,terms⟩

theorem ready_terms (bound : Bound d r host) (ready : Ready d c g e) :
    Terms d.frozen.policy (invocation c) := by
  have checks := ((dispatch_iff bound.valid c g e).mp ready).2.2.2.1
  simpa only [invocation,Terms,Array.length_toList] using
    And.intro checks.2.1 (And.intro checks.2.2.1 checks.2.2.2.1)

/-- Recover exact snapshot equality from the decoded fields, all thirteen
    replayed sections and the stable encoded certificate. This works
    before any actual guest result or successful process exit. -/
theorem recovered (bound : Bound d r host) {op} (terms : Terms d.frozen.policy op)
    (start : prepareChild w.job (wire (packet d random op)) = some (x,f)) :
    x = packet d random op ∧ f.record = r ∧ snapshot f = some d.held ∧
    f.record.name = x.frozen.name ∧ f.record.text = x.frozen.text ∧
    f.record.host = host ∧ f.emitted = r.inner ∧ f.stable = some d.held.evidence := by
  have ok := (prepares ..).mp start
  have pkt := unique ok.good (exact_packet bound terms) ok.exact.symm
  subst x
  have eq : r.encode = f.record.encode := bound.certified.exactBytes.trans ok.record
  have same := (Binding.unique bound.certified.fits eq).symm
  have cert : f.stable = some d.held.evidence := ok.certificate
  refine ⟨rfl,same,?_,?_,?_,?_,?_,cert⟩
  · rw [snapshot,cert,same,bound.certified.exactBytes,← bound.parts,← bound.version]
    rfl
  · rw [same]; exact bound.name.symm
  · rw [same]; exact bound.text.symm
  · rw [same]; exact bound.certified.provider
  · rw [ok.emitted,same]

theorem install_ready (bound : Bound d r host) {out}
    (ok : handle w (wire (packet d random .install)) = some out) :
    installed (w.job.build.hash (wire (packet d random .install))) out.response ∧
    install d d.frozen.original.companion (snapshot out.capture) := by
  have start := (prepares ..).mpr ((handle_iff ..).mp ok).1
  obtain ⟨eq,_,fresh,_⟩ := recovered (w := w) bound (op := .install) trivial start
  exact ⟨(install_reply ok (by rw [eq]; rfl)).1,
    Deployment.install_iff.mpr ⟨approved_subject bound,rfl,fresh⟩⟩

theorem before_invoke (bound : Bound d r host) (ready : Ready d c g e)
    {allow t} (trusted : e.signature = true →
      Approval.endorsed allow (Approval.message t d.frozen.policy d.frozen.digests))
    (start : prepareChild w.job (wire (packet d random (invocation c))) = some (x,f)) :
    x = packet d random (invocation c) ∧ f.record = r ∧
    f.stable = some d.held.evidence ∧ f.emitted = r.inner ∧ g = [] ∧
    Approval.gate allow t d (snapshot f) (shown d.frozen c) c.input.size c.budget 0 := by
  obtain ⟨same,record,snap,_,_,_,image,cert⟩ :=
    recovered (w := w) bound (ready_terms bound ready) start
  exact ⟨same,record,cert,image,worker_gate (approved_subject bound) ready trusted _ snap⟩
end WorkerRequest
