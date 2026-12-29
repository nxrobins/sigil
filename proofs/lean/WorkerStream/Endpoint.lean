import WorkerStream.Exchange

namespace WorkerStream
open Functional.Wasm hiding Bytes Request header
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def session (d : Endpoint) (c : Call) (p : Program) (random : Digest) (u : Run) : Session :=
  ⟨core p u,random,exchange p u (wire (packet d random (invocation c)))⟩

variable {p : Program} {u : Run} {z : Digest} {d : Endpoint}
  {r : Binding.Record} {host : Bytes} {g : Grants} {c : Call} {e : Conditions}

theorem transfer (d : Endpoint) (c : Call) (p : Program) (z : Digest) (u : Run) :
    Transfer d c (session d c p z u) := by
  intro bs got
  exact ((exchange_iff p u (wire (packet d z (invocation c))) bs).mp got).2

theorem acknowledgement (bound : Bound d r host) {bs : Bytes}
    (ok : Received (wire (packet d z .install))
      (exchange p u (wire (packet d z .install))) bs) :
    Progress p u (wire (packet d z .install)) bs ∧
    installed (p.build.hash (wire (packet d z .install))) bs ∧
    (∀ tag a, decode tag bs ≠ some a) ∧
    ∃ out, handle (core p u) (wire (packet d z .install)) = some out ∧
      out.response = bs ∧ install d d.frozen.original.companion (snapshot out.capture) := by
  obtain ⟨progress,out,child,rfl⟩ := (exchange_iff ..).mp ok
  obtain ⟨ack,installedOK⟩ := install_ready bound child
  exact ⟨progress,ack,fun tag a h => (distinct tag _ _ a h).1 ack,out,child,rfl,installedOK⟩

def stages (d : Endpoint) (c : Call) (p : Program) (z : Digest) (u : Run) (a : Reply) : Prop :=
  let frame := wire (packet d z (invocation c))
  let bs := reply (p.build.hash frame) a
  Progress p u frame bs ∧ ∃ out ans,
    handle (core p u) frame = some out ∧ out.response = bs ∧
    p.invoke out.capture c.input.toList c.budget [] = some ans ∧ ans.val = a

/-- Exact decision criterion. Neither Transfer nor a successful
    Received predicate or a correct guest return is an input premise. -/
theorem decided (bound : Bound d r host) (p : Program) (z : Digest) (u : Run)
    (c : Call) (g : Grants) (e : Conditions) (a : Reply) :
    (decideCall d c g e (parent d (session d c p z u))).decision = .returned a ↔
      Ready d c g e ∧ e.recheck = none ∧ e.signatureAgain = true ∧ e.finalLease = true ∧
        a = expectedReply d.frozen c ∧ e.onTime = true ∧ stages d c p z u a := by
  have pipe := transfer d c p z u
  constructor
  · intro ok
    obtain ⟨ready,_,auth,sig,lease,eq,time⟩ := (accepted ..).mp ok
    obtain ⟨out,done⟩ := exact_child bound pipe ok
    obtain ⟨ans,run,value⟩ := done.invoked
    have received := ((accepted ..).mp ok).2.1.2.2
    have progress := ((exchange_iff p u (wire (packet d z (invocation c))) _).mp received).1
    exact ⟨ready,auth,sig,lease,eq,time,progress,out,ans,done.origin,done.response,run,value⟩
  · rintro ⟨ready,auth,sig,lease,eq,time,progress,out,ans,child,res,run,value⟩
    refine (decision_iff bound pipe _).mpr
      ⟨ready,auth,sig,lease,eq,time,out,ans,child,?_,run,value⟩
    rw [res]
    exact (exchange_iff ..).mpr ⟨progress,out,child,res⟩

theorem withheld (no : ¬ stages d c p z u (expectedReply d.frozen c))
    (bound : Bound d r host) (e : Conditions) (g : Grants) :
    ∃ reason, (decideCall d c g e (parent d (session d c p z u))).decision = .refused reason := by
  cases h : (decideCall d c g e (parent d (session d c p z u))).decision with
  | refused reason => exact ⟨_,rfl⟩
  | returned a =>
    obtain ⟨_,_,_,_,rfl,_,yes⟩ := (decided bound ..).mp h
    contradiction

def target : Platform → UInt8
  | .darwin => 1
  | .linux => 2

/-- The approval context fixes both the worker digest and the target.
    Its remaining fields still come from the trusted operator binding. -/
def context (t : Approval.Context) (p : Program) : Approval.Context :=
  {t with worker := p.pin, target := target p.os}

theorem secure (bound : Bound d r host)
    {q : Deployment.State Bytes} {last i} {t : Approval.Context}
    (path : Restart.History (readBE t.domain.val) (.offline last) q)
    (owns : holds d i q) {allow : Approval.Allowed} {ns a}
    (trusted : e.signature = true → e.signatureAgain = true →
      Approval.endorsed allow (Approval.message (context t p) d.frozen.policy d.frozen.digests))
    (ok : (decideCall d c g (timed e ns) (parent d (session d c p z u))).decision = .returned a) :
    Delivered d r c g e (session d c p z u) ns a (context t p) allow ∧
    stages d c p z u a ∧ p.hashImage (collect u.image.chunks) = (context t p).worker ∧
    allow (context t p) d.frozen.policy d.frozen.digests := by
  have delivered := delivery (t := context t p) (e := e) (allow := allow) bound
    (transfer d c p z u) path owns trusted ok
  obtain ⟨_,_,_,_,_,_,steps⟩ := (decided bound ..).mp ok
  exact ⟨delivered,steps,steps.1.image.2.2.2.2.2.2.1,
    (Approval.exact_endorsement allow (context t p) bound.valid).mp
      (trusted delivered.2.2.1 delivered.2.2.2.1)⟩
end WorkerStream
