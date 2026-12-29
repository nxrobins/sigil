import WorkerStartup.Startup

namespace WorkerStartup
open Functional.Wasm hiding Bytes Request header
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue WorkerStream

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

variable {a : Entry} {t : Approval.Context} {d : Endpoint} {p : Program}
  {z : Digest} {u : Run} {r : Binding.Record} {host : Bytes}
  {allow : Approval.Allowed}

def criteria (a : Entry) (t : Approval.Context) (d : Endpoint) (p : Program)
    (z : Digest) (u : Run) : Prop :=
  let key := readBE t.domain.val
  let bs := wire (packet d z .install)
  good (opening a.op key d.frozen.policy) ∧
  good (load a.release (p.build.hash d.frozen.original.companion == a.companionPin)) ∧
  good (launch a.dispatch key (generation d)
    (checkReply (p.build.hash bs) a.dispatch (replyTo d p z u))) ∧
  p.build.hash d.held.record ∈ a.boundRecords ∧ a.elapsed < wall

theorem run_iff (a t d p z u) :
    (run a t d p z u).error = none ↔ criteria a t d p z u := by
  simp [run,plan,pipeline_iff,append_checks,criteria,and_assoc]

/-- Source and stable certificate fields come from the installed bytes.
    The provider field is the digest of the certified canonical profile.
    The trusted operator still supplies the domain, key and pinned report. -/
def signed (t : Approval.Context) (d : Endpoint) (p : Program) (profile : Bytes) : Approval.Context :=
  { context t p with
    provider := p.build.hash profile, name := p.build.hash d.frozen.name,
    source := p.build.hash d.frozen.text, certificate := p.build.hash d.held.evidence }

theorem signed_fields (bound : Bound d r host) (t : Approval.Context) (p : Program) :
    (signed t d p host).provider = p.build.hash r.host ∧
    (signed t d p host).name = p.build.hash r.name ∧
    (signed t d p host).source = p.build.hash r.text ∧
    (signed t d p host).certificate = p.build.hash d.held.evidence ∧
    (signed t d p host).target = target p.os ∧ (signed t d p host).worker = p.pin := by
  simp [signed,context,bound.name,bound.text,bound.certified.provider]

/-- A supplied signature bit is never treated as an authorization. This
    boundary trusts the verifier and the operator's binding of all fields. -/
def Authentic (a : Entry) (t : Approval.Context) (d : Endpoint) (p : Program)
    (host : Bytes) (allow : Approval.Allowed) : Prop :=
  a.dispatch.auth = true → a.dispatch.again = true →
    Approval.endorsed allow
      (Approval.message (signed t d p host) d.frozen.policy d.frozen.digests)

structure Live (a : Entry) (t : Approval.Context) (d : Endpoint) (p : Program)
    (z : Digest) (u : Run) (host : Bytes) (allow : Approval.Allowed) : Prop where
  reservation : Reserved a.op (readBE t.domain.val) d.frozen.policy
  pinned : p.build.hash d.frozen.original.companion = a.companionPin
  listed : p.build.hash d.held.record ∈ a.boundRecords
  certificate : a.release.observed.valid = true
  slots : a.dispatch.active < 4
  checkedBefore : WorkerLease.ExactCopies a.dispatch.before (readBE t.domain.val) (generation d)
  checkedAfter : WorkerLease.ExactCopies a.dispatch.after (readBE t.domain.val) (generation d)
  clocks : a.release.elapsed < wall ∧ a.dispatch.elapsed < wall ∧ a.elapsed < wall
  verified : a.dispatch.auth = true ∧ a.dispatch.again = true
  approval : Approval.endorsed allow
      (Approval.message (signed t d p host) d.frozen.policy d.frozen.digests)
  allowed : allow (signed t d p host) d.frozen.policy d.frozen.digests
  progress : let bs := wire (packet d z .install)
             Progress p u bs (prefixBytes (p.build.hash bs))
  ready : WorkerLease.Opened d p a.op.previous
  history : Restart.History (readBE t.domain.val) (.offline a.op.previous) (.live d [])

theorem live (bound : Bound d r host) (trust : Authentic a t d p host allow)
    (ok : (run a t d p z u).error = none) : Live a t d p z u host allow := by
  obtain ⟨op,release,worker,listed,time⟩ := (run_iff ..).mp ok
  have h := reserved op
  obtain ⟨pin,cert,early,_⟩ := loaded release
  obtain ⟨pre,permit,_,post,verified,inner⟩ := launched worker
  obtain ⟨firstSig,secondSig,reply⟩ := (reply_iff ..).mp verified
  have auth := trust firstSig secondSig
  have got := (transport_iff ..).mp reply
  have ack := acknowledgement bound got
  have opened : WorkerLease.Opened d p a.op.previous :=
    ⟨h.newer,z,u,_,got⟩
  have path := WorkerLease.publication bound opened (ops := []) (s := {}) rfl
    (readBE t.domain.val)
  exact ⟨h,eq_of_beq pin,listed,cert,permit,pre,post,⟨early,inner,time⟩,
    ⟨firstSig,secondSig⟩,auth,(Approval.exact_endorsement _ _ bound.valid).mp auth,
    ack.1,opened,path⟩

/-- A real handle fixes the route, including service fuel. It has no
    fallback. No call is modeled as dispatched if startup did not issue it. -/
def invoke (a : Entry) (t : Approval.Context) (d : Endpoint) (p : Program)
    (z : Digest) (u : Run) (w : WorkerLease.Window) (e : Conditions)
    (c : Call) (g : Grants) (nonce : Digest) (child : Run) (ns : Nat) : Admission.Decision :=
  match (run a t d p z u).error with
  | some f => .refused f.code
  | none => WorkerLease.verdict d t w e p {c with route := a.op.route} g nonce child ns

theorem no_fallback {f : Cause} (err : (run a t d p z u).error = some f)
    (w e c g nonce child ns) :
    invoke a t d p z u w e c g nonce child ns = .refused f.code := by
  simp [invoke,err]

theorem delivered (bound : Bound d r host) (trust : Authentic a t d p host allow)
    {w : WorkerLease.Window} {e : Conditions} {c : Call} {g : Grants}
    {nonce : Digest} {child : Run} {ns answer}
    (events : w.Recorded (readBE t.domain.val) (generation d))
    (ok : invoke a t d p z u w e c g nonce child ns = .returned answer) :
    let actual := {c with route := a.op.route}
    Live a t d p z u host allow ∧ WorkerLease.Protected d w (readBE t.domain.val) ∧
      Delivered d r actual g (WorkerLease.gate t d w e) (session d actual p nonce child)
        ns answer (signed t d p host) allow ∧ stages d actual p nonce child answer ∧
      p.hashImage (collect child.image.chunks) = (signed t d p host).worker ∧
      allow (signed t d p host) d.frozen.policy d.frozen.digests := by
  unfold invoke at ok
  cases status : (run a t d p z u).error with
  | some f => simp [status] at ok
  | none =>
    rw [status] at ok
    have start := live bound trust status
    exact ⟨start, WorkerLease.delivered (e := e) (t := signed t d p host) bound start.ready events
      (fun _ _ => start.approval) ok⟩

end WorkerStartup
