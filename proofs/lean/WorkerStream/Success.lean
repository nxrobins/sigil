import WorkerStream.Endpoint

namespace WorkerStream
open Functional.Wasm hiding Bytes Request header
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-- Healthy build and capture observations. The socket and setup
    obligations are separate, as are the empty-grant launcher results. -/
structure Built (p : Program) (d : Endpoint) (r : Binding.Record) : Prop where
  profile : p.build.supported = true
  proof : p.build.proof = p.build.pinned
  digests : d.frozen.digests = seals p.build d.held.record
  compiled : p.compile d.frozen.name d.frozen.text = some (captured d r)

variable {p : Program} {u : Run} {d : Endpoint} {c : Call} {e : Conditions} {g : Grants}
  {r : Binding.Record} {host : Bytes} {z : Digest} {out : Receipt}

theorem healthy (built : Built p d r) (setup : Installed p.os u.setup) :
    Available (core p u) d r :=
  ⟨(restricted_iff ..).mpr setup,rfl,built.profile,built.proof,built.digests,built.compiled,rfl⟩

/-- Recover the entire capture and observed launcher call from success,
    without assuming the launcher obeys the output specification. -/
theorem actual (bound : Bound d r host) (terms : Terms d.frozen.policy (invocation c))
    (ok : handle (core p u) (wire (packet d z (invocation c))) = some out) :
    Built p d r ∧ out.capture = captured d r ∧ ∃ ans,
      p.invoke (captured d r) c.input.toList c.budget [] = some ans ∧
      out.response = reply (p.build.hash (wire (packet d z (invocation c)))) ans.val := by
  have valid := ((handle_iff ..).mp ok).1
  obtain ⟨op,recEq,_,_,_,_,image,stable⟩ :=
    recovered (w := core p u) (random := z) bound terms ((prepares ..).mpr valid)
  have exact : out.capture = captured d r := by
    obtain ⟨_,⟨_,_,_,_⟩,_⟩ := out
    have binary := valid.binary
    simp only [captured,WorkerRequest.Capture.mk.injEq] at *
    exact ⟨recEq,stable,image,binary⟩
  have fresh := valid.fresh
  have sealedOK := valid.digests
  rw [exact,op] at fresh
  rw [op] at sealedOK
  obtain ⟨ans,inv,decoded,_⟩ := call_reply ok
    (show out.packet.op = .call c.budget c.input.toList by rw [op]; rfl)
  rw [exact] at inv
  exact ⟨⟨valid.profile,valid.proof,sealedOK,fresh⟩,exact,ans,inv,((decode_iff ..).mp decoded).2⟩

def Works (p : Program) (d : Endpoint) (r : Binding.Record) (c : Call) (a : Reply) : Prop :=
  Built p d r ∧ ∃ ans, p.invoke (captured d r) c.input.toList c.budget [] = some ans ∧ ans.val = a

theorem execution (bound : Bound d r host) (ready : Ready d c g e) (a : Reply) :
    stages d c p z u a ↔ Works p d r c a ∧
      Progress p u (wire (packet d z (invocation c)))
        (reply (p.build.hash (wire (packet d z (invocation c)))) a) := by
  constructor
  · rintro ⟨progress,out,ans,child,_,run,val⟩
    obtain ⟨built,same,_⟩ := actual bound (ready_terms bound ready) child
    rw [same] at run
    exact ⟨⟨built,ans,run,val⟩,progress⟩
  · rintro ⟨⟨built,ans,run,rfl⟩,progress⟩
    have ok := emits (s := session d c p z u) bound (healthy built progress.limits) ready run
    exact ⟨progress,_,ans,ok,rfl,run,rfl⟩

/-- Both directions of call success. All read and write progress and
    setup conditions are now explicit, even for a wrong guest result. -/
theorem criteria (bound : Bound d r host) (p : Program) (z : Digest) (u : Run)
    (c : Call) (g : Grants) (e : Conditions) (a : Reply) :
    (decideCall d c g e (parent d (session d c p z u))).decision = .returned a ↔
      Ready d c g e ∧ e.recheck = none ∧ e.signatureAgain = true ∧ e.finalLease = true ∧
        a = expectedReply d.frozen c ∧ e.onTime = true ∧ Works p d r c a ∧
          Progress p u (wire (packet d z (invocation c)))
            (reply (p.build.hash (wire (packet d z (invocation c)))) a) := by
  rw [decided bound]
  apply and_congr_right
  intro ready
  rw [execution bound ready]

def uninterrupted (img : Image) (setup : Setup) (frame bs : Bytes) : Run :=
  ⟨img,setup,direct frame,direct bs,immediate⟩

theorem progress {img setup frame bs}
    (check : Checked p.pin p.hashImage img) (resources : Installed p.os setup)
    (small : List.length frame ≤ 4330754) (size : List.length bs ≤ 4148) :
    Progress p (uninterrupted img setup frame bs) frame bs := by
  obtain ⟨xs,a⟩ := attainable .request frame small
  obtain ⟨ys,b⟩ := attainable .response bs size
  exact ⟨check,resources,⟨xs,(channel_iff ..).mp a⟩,⟨ys,(channel_iff ..).mp b⟩,immediate_clean _⟩

theorem attainable_call (bound : Bound d r host) (z : Digest)
    {img setup} (check : Checked p.pin p.hashImage img) (resources : Installed p.os setup)
    (ready : Ready d c g e)
    (rest : e.recheck = none ∧ e.signatureAgain = true ∧ e.finalLease = true ∧ e.onTime = true)
    (works : Works p d r c (expectedReply d.frozen c)) :
    ∃ u, (decideCall d c g e (parent d (session d c p z u))).decision =
      .returned (expectedReply d.frozen c) := by
  let frame := wire (packet d z (invocation c))
  let bs := reply (p.build.hash frame) (expectedReply d.frozen c)
  have fit : frame.length ≤ 4330754 := wire_bound (exact_packet bound (ready_terms bound ready))
  obtain ⟨built,ans,run,val⟩ := works
  have size : bs.length ≤ 4148 := by
    unfold bs
    rw [reply_length,← val]
    have := ans.property.2
    omega
  refine ⟨uninterrupted img setup frame bs,(criteria bound ..).mpr
    ⟨ready,rest.1,rest.2.1,rest.2.2.1,rfl,rest.2.2.2,?_,progress check resources fit size⟩⟩
  exact ⟨built,ans,run,val⟩

theorem attainable_install (bound : Bound d r host) (built : Built p d r) (z : Digest)
    {img setup} (check : Checked p.pin p.hashImage img) (resources : Installed p.os setup) :
    let frame := wire (packet d z .install)
    ∃ u, Received frame (exchange p u frame) (prefixBytes (p.build.hash frame)) := by
  intro frame
  have fit : frame.length ≤ 4330754 := wire_bound (exact_packet bound trivial)
  let u := uninterrupted img setup frame (prefixBytes (p.build.hash frame))
  have done := installs (w := core p u) bound (healthy built resources) z
  exact ⟨u,(exchange_iff ..).mpr ⟨progress check resources fit
     (by rw [prefix_size]; decide),_,done,rfl⟩⟩
end WorkerStream
