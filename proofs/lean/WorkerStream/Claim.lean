import WorkerStream.Serial

namespace WorkerStream
open Functional.Wasm hiding Bytes Request header
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def AtService (d : Endpoint) (r : Binding.Record) (host : Bytes) : Prop :=
  Bound d r host ∧ ∀ p : Program,
  (∀ live (xs : List Dispatch), series d live ((xs.map (step d p)).map (fullSample d)) =
     series d live ((xs.map (step d p)).map (localSample d))) ∧
  (∀ live xs ys, Together d p xs ys →
    publicHistory d live (xs.map (step d p)) = publicHistory d live (ys.map (step d p))) ∧
  (∀ z u bs, let frame := wire (packet d z .install)
    Received frame (exchange p u frame) bs →
    Progress p u frame bs ∧ installed (p.build.hash frame) bs ∧
    (∀ tag a, decode tag bs ≠ some a) ∧
    ∃ out, handle (core p u) frame = some out ∧ out.response = bs ∧
      install d d.frozen.original.companion (snapshot out.capture)) ∧
  (∀ z img setup, Checked p.pin p.hashImage img → Installed p.os setup →
    (Built p d r → let frame := wire (packet d z .install)
      ∃ u, Received frame (exchange p u frame) (prefixBytes (p.build.hash frame))) ∧
    ∀ c g e, Ready d c g e →
      (e.recheck = none ∧ e.signatureAgain = true ∧ e.finalLease = true ∧ e.onTime = true) →
      Works p d r c (expectedReply d.frozen c) →
      ∃ u, (decideCall d c g e (parent d (session d c p z u))).decision =
        .returned (expectedReply d.frozen c)) ∧
  ∀ c g e z u,
    (∀ a, (decideCall d c g e (parent d (session d c p z u))).decision = .returned a ↔
      Ready d c g e ∧ e.recheck = none ∧ e.signatureAgain = true ∧ e.finalLease = true ∧
        a = expectedReply d.frozen c ∧ e.onTime = true ∧ Works p d r c a ∧
          Progress p u (wire (packet d z (invocation c)))
            (reply (p.build.hash (wire (packet d z (invocation c)))) a)) ∧
    ∀ q last i (t : Approval.Context) (allow : Approval.Allowed) ns a,
      Restart.History (readBE t.domain.val) (.offline last) q → holds d i q →
      (e.signature = true → e.signatureAgain = true →
        Approval.endorsed allow (Approval.message (context t p) d.frozen.policy d.frozen.digests)) →
      (decideCall d c g (timed e ns) (parent d (session d c p z u))).decision = .returned a →
      Delivered d r c g e (session d c p z u) ns a (context t p) allow ∧
        stages d c p z u a ∧ p.hashImage (collect u.image.chunks) = (context t p).worker ∧
        allow (context t p) d.frozen.policy d.frozen.digests

theorem for_pilot {d r host} (bound : Bound d r host) : AtService d r host := by
  refine ⟨bound,fun p => ⟨fun live xs => erasure bound p xs live,
    fun live _ _ pair => history_eq bound pair live,
    fun _ _ _ => acknowledgement bound,?_,?_⟩⟩
  · intro z img setup image installed
    exact ⟨fun built => attainable_install bound built z image installed,
      fun _ _ _ => attainable_call bound z image installed⟩
  · intro c g e z u
    exact ⟨criteria bound p z u c g e,fun _ _ _ _ _ _ _ path owns => secure bound path owns⟩
end WorkerStream
