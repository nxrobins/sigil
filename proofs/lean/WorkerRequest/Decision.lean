import WorkerRequest.Transfer

namespace WorkerRequest
open Functional.Wasm hiding Bytes Request header
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply Deployment Catalogue

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

variable {d : Endpoint} {r : Binding.Record} {host : Bytes}
  {s : Session} {c : Call} {e : Conditions} {g : Grants}

theorem field_sizes (bound : Bound d r host) (s : Session) :
    Bounded d (link s) :=
  ⟨bound.nameSize,bound.textSize,record_size bound,bound.certSize⟩

/-- Exact success criterion using child execution and an actual receive.
    It needs no premise that the parent decoder or comparator succeeds. -/
theorem decision_iff (bound : Bound d r host) (pipe : Transfer d c s) (a : Reply) :
    (decideCall d c g e (parent d s)).decision = .returned a ↔
    Ready d c g e ∧ e.recheck = none ∧ e.signatureAgain = true ∧ e.finalLease = true ∧
    a = expectedReply d.frozen c ∧ e.onTime = true ∧
    ∃ out ans, handle s.worker (inputFrame d c s) = some out ∧
      Received (inputFrame d c s) s.events out.response ∧
      s.worker.invoke out.capture c.input.toList c.budget [] = some ans ∧ ans.val = a := by
  constructor
  · intro ok
    obtain ⟨out,child⟩ := exact_child bound pipe ok
    obtain ⟨ready,full,auth,sigOK,lease,ans,time⟩ := (accepted ..).mp ok
    obtain ⟨v,actual,eq⟩ := child.invoked
    refine ⟨ready,auth,sigOK,lease,ans,time,out,v,child.origin,?_,actual,eq⟩
    rw [child.response]; exact full.2.2
  · rintro ⟨ready,auth,sigOK,lease,ans,time,out,v,origin,got,actual,eq⟩
    have checks := ((handle_iff ..).mp origin).1
    have op := (recovered (random := s.random) (w := s.worker) bound (ready_terms bound ready)
      ((prepares ..).mpr checks)).1
    obtain ⟨value,run,read,_⟩ := call_reply origin
      (show out.packet.op = .call c.budget c.input.toList by rw [op]; rfl)
    have same := Option.some.inj (run.symm.trans actual)
    rw [same,eq] at read
    obtain ⟨range,response⟩ := (decode_iff ..).mp read
    rw [response] at got
    exact (accepted ..).mpr ⟨ready,⟨rfl,range,got⟩,auth,sigOK,lease,ans,time⟩

/-- Successful delivery requires both the authorization at dispatch
    and the approval after transport. The child does no signing. -/
def Delivered (d : Endpoint) (r : Binding.Record) (c : Call) (g : Grants)
    (e : Conditions) (s : Session) (ns : Nat) (a : Reply)
    (t : Approval.Context) (allow : Approval.Allowed) : Prop :=
  g = [] ∧ PresentedExactly d.frozen c ∧ e.signature = true ∧ e.signatureAgain = true ∧
  e.initialLease = true ∧ e.finalLease = true ∧ ns < 10000000000 ∧
  a = expectedReply d.frozen c ∧ Exact d c (history d c s) a ∧
  (∃ out, Completed d r c s a out ∧
    Approval.gate allow t d (snapshot out.capture) (shown d.frozen c) c.input.size c.budget 0) ∧
  ∃ p analysis subject, Binding.Raw r p analysis ∧ contract subject = d.frozen.policy.required ∧
    Security.ModelSecurity subject r.sections ∧ allow t d.frozen.policy d.frozen.digests ∧
    shown d.frozen c = d.frozen.original ∧ Agrees subject c a ∧
    Completion subject r.sections (freshRequest r.sections.inner.data.toList) c.input c.budget

theorem delivery (bound : Bound d r host) (pipe : Transfer d c s)
    {q : Deployment.State Bytes} {last i} {t : Approval.Context}
    (path : Restart.History (readBE t.domain.val) (.offline last) q)
    (owns : holds d i q) {allow : Approval.Allowed} {ns a}
    (trusted : e.signature = true → e.signatureAgain = true →
      Approval.endorsed allow (Approval.message t d.frozen.policy d.frozen.digests))
    (ok : (decideCall d c g (timed e ns) (parent d s)).decision = .returned a) :
    Delivered d r c g e s ns a t allow := by
  have checked : (decideCall d c g (timed e ns) (history d c s)).decision = .returned a := by
    rw [same_parent bound pipe]; exact ok
  obtain ⟨ng,shownOK,_,exact,lease,time,answer,all⟩ :=
    secured (e := timed e ns) (allow := allow) path owns bound.certified bound.name bound.text
      bound.parts (field_sizes bound s) trusted checked
  obtain ⟨ready,_,_,signed,_,_,_⟩ := (accepted ..).mp ok
  have terms := (dispatch_iff bound.valid _ _ _).mp ready
  obtain ⟨out,child⟩ := exact_child bound pipe ok
  obtain ⟨_,_,_,_,_,gate⟩ := before_invoke (allow := allow) (t := t) (w := s.worker)
    (random := s.random) bound ready (fun h => trusted h signed)
    ((prepares ..).mpr child.checks)
  exact ⟨ng,shownOK,((prepared _).mp ready.2).2.2.1,signed,terms.2.2.1,lease,
    of_decide_eq_true time,answer,exact,⟨out,child,gate⟩,all⟩
end WorkerRequest
