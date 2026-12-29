import WorkerRequest.Serial

namespace WorkerRequest
open Functional.Wasm hiding Bytes Request header
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply Deployment Catalogue

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-- A concrete instance carries the original signed-pilot assumptions
    and binds an actual stable v9 encoding to its reviewed record. -/
def AtEndpoint (d : Endpoint) (r : Binding.Record) (host : Bytes) : Prop :=
  Bound d r host ∧
  WorkerReply.ForRecord d.frozen.policy.required d.held.record host r ∧
  (∀ live left right, Connected d live left → Connected d live right →
    Aligned d (left.map (projected d)) (right.map (projected d)) →
    publicHistory d live left = publicHistory d live right) ∧
  (∀ w n out, handle w (wire (packet d n .install)) = some out →
    installed (w.job.build.hash (wire (packet d n .install))) out.response ∧
      install d d.frozen.original.companion (snapshot out.capture)) ∧
  ∀ c g e s, Transfer d c s →
    (handle s.worker (inputFrame d c s) = none →
      ∃ reason, (decideCall d c g e (parent d s)).decision = .refused reason) ∧
    (∀ a, (decideCall d c g e (parent d s)).decision = .returned a ↔
      Ready d c g e ∧ e.recheck = none ∧ e.signatureAgain = true ∧ e.finalLease = true ∧
      a = expectedReply d.frozen c ∧ e.onTime = true ∧
      ∃ out ans, handle s.worker (inputFrame d c s) = some out ∧
        Received (inputFrame d c s) s.events out.response ∧
        s.worker.invoke out.capture c.input.toList c.budget [] = some ans ∧ ans.val = a) ∧
    ∀ q last i (t : Approval.Context) (allow : Approval.Allowed) ns a,
      Restart.History (readBE t.domain.val) (.offline last) q → holds d i q →
      (e.signature = true → e.signatureAgain = true →
        Approval.endorsed allow (Approval.message t d.frozen.policy d.frozen.digests)) →
      (decideCall d c g (timed e ns) (parent d s)).decision = .returned a →
      Delivered d r c g e s ns a t allow

theorem per_endpoint {d : Endpoint} {r : Binding.Record} {host}
    (bound : Bound d r host) : AtEndpoint d r host := by
  refine ⟨bound,WorkerReply.linked bound.certified,fun _ _ _ => paired bound,
    fun _ _ _ => install_ready bound,?_⟩
  intro c g e s pipe
  exact ⟨fun no => suppressed pipe no g e,decision_iff bound pipe,
    fun _ _ _ _ _ _ _ path owns => delivery bound pipe path owns⟩

def published (ct : Contract) (r : Binding.Record) (record cert digests : Bytes) : Endpoint :=
  ⟨⟨⟨ct,1,4096,2^64-1⟩,r.name,r.text,digests⟩,record,r.sections,9,cert⟩

theorem for_pilot {ct r record host} (proof : Binding.Certified ct record host r)
    (policyOK : Policy.Valid ⟨ct,1,4096,2^64-1⟩)
    (textSize : r.text.length ≤ 65536)
    (textUTF8 : r.text.toByteArray.validateUTF8 = true)
    {cert digests : Bytes} (ds : digests.length = 160)
    (certSize : cert.length ≤ 65536) (encoded : cert ≠ []) :
    AtEndpoint (published ct r record cert digests) r host := by
  apply per_endpoint
  refine ⟨proof,rfl,rfl,rfl,rfl,⟨policyOK,ds⟩,?_,textSize,certSize,?_⟩
  · show r.name.length ≤ 1024
    rw [proof.single]; decide
  · show SubjectOK r.name r.text record cert
    rw [proof.single,← proof.exactBytes]
    exact ⟨("pilot.sigil" : String).isValidUTF8 |> ByteArray.validateUTF8_eq_true_iff.mpr,
      by decide,by decide,textUTF8,by simp [Binding.Record.encode],encoded⟩
end WorkerRequest
