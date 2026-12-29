import WorkerLease.Order

namespace WorkerLease
open Functional.Wasm hiding Bytes Request header
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue
open WorkerStream

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {p : Program} {d : Endpoint} {r : Binding.Record} {host : Bytes}
  {w : Window} {key last : Nat} {c : Call} {g : Grants} {e : Conditions}
  {z : Digest} {u : Run} {a : Reply} {ns : Nat} {t : Approval.Context} {allow : Approval.Allowed}

/-- The proof of a captured subject is reusable under a newly checked
    policy with the same contract. Actual digests must still match the
    build. Endorsement, installation and both checks use this new tuple. -/
def rebind (d : Endpoint) (policy : Policy) (digests : Bytes) : Endpoint :=
  {d with frozen := {d.frozen with policy, digests}}

theorem same_subject (bound : Bound d r host) {policy : Policy} {digests : Bytes}
    (ct : policy.required = d.frozen.policy.required)
    (valid : policy.Valid) (size : digests.length = 160) :
    Bound (rebind d policy digests) r host := by
  refine ⟨?_,bound.name,bound.text,bound.parts,bound.version,⟨valid,size⟩,
    bound.nameSize,bound.textSize,bound.certSize,bound.wellFormed⟩
  simpa only [rebind,ct] using bound.certified

/-- An installation acknowledgement at a strictly higher generation.
    This is a necessary observation. Durable reservation, protected
    storage, installation authorization and configuration remain trusted. -/
def Opened (d : Endpoint) (p : Program) (last : Nat) : Prop :=
  last < generation d ∧ ∃ z u bs,
    let frame := wire (packet d z .install)
    Received frame (exchange p u frame) bs

theorem publication (bound : Bound d r host) (issued : Opened d p last)
    {ops s} (run : replay {} ops = some s) (key : Nat) :
    Restart.History key (.offline last) (project d s) := by
  obtain ⟨fresh,z,u,bs,accepted⟩ := issued
  obtain ⟨_,_,_,out,_,_,installed⟩ := acknowledgement (p := p) (z := z) (u := u) bound accepted
  have begin : Deployment.Path (.offline last) [.reserve,.publish] (project d {}) :=
    .cons (.reserve fresh bound.valid.1.2.1) (.cons (.publish installed) (.nil _))
  exact .localRun (compose begin (path d run))

def gate (t : Approval.Context) (d : Endpoint) (w : Window) (e : Conditions) :=
  w.observe (readBE t.domain.val) (generation d) e

def verdict (d : Endpoint) (t : Approval.Context) (w : Window) (e : Conditions)
    (p : Program) (c : Call) (g : Grants) (z : Digest) (u : Run) (ns : Nat) :=
  (decideCall d c g (timed (gate t d w e) ns) (parent d (session d c p z u))).decision

/-- The call keeps its actual guard through the final check and comparison.
    A later concurrent probe can set the latch even before guard release. -/
def Protected (d : Endpoint) (w : Window) (key : Nat) : Prop :=
  holds d w.id (project d w.initial) ∧ holds d w.id (project d w.final) ∧
  holds d w.id (project d w.out) ∧ enabled w.out .clear = false ∧
  [.upgrade w.id,.first w.id,.lock w.id].Sublist w.arrival ∧
  w.initial.failed = false ∧ ExactCopies w.first key (generation d) ∧
  w.final.failed = false ∧ ExactCopies w.last key (generation d)

theorem protected_call (recorded : w.Recorded (readBE t.domain.val) (generation d))
    (ok : verdict d t w e p c g z u ns = .returned a) :
    replay {} (w.steps (readBE t.domain.val) (generation d)) = some w.out ∧
      Protected d w (readBE t.domain.val) := by
  obtain ⟨ready,_,_,_,lastOK,_⟩ := (accepted ..).mp ok
  obtain ⟨_,enteredOK,firstOK,_⟩ := (began ..).mp ready.1
  obtain ⟨run,x,y,out⟩ := interval (e := e) recorded enteredOK
  exact ⟨run,x,y,out,reader_blocks d out (xs := []) rfl (by simp),
    admission_order recorded,((check_iff ..).mp firstOK).1,((check_iff ..).mp firstOK).2,(check_iff ..).mp lastOK⟩

theorem delivered (bound : Bound d r host) (issued : Opened d p last)
    (recorded : w.Recorded (readBE t.domain.val) (generation d))
    (trusted : e.signature = true → e.signatureAgain = true →
      Approval.endorsed allow (Approval.message (context t p) d.frozen.policy d.frozen.digests))
    (ok : verdict d t w e p c g z u ns = .returned a) :
    Protected d w (readBE t.domain.val) ∧
    Delivered d r c g (gate t d w e) (session d c p z u) ns a (context t p) allow ∧
    stages d c p z u a ∧ p.hashImage (collect u.image.chunks) = (context t p).worker ∧
    allow (context t p) d.frozen.policy d.frozen.digests := by
  obtain ⟨run,held⟩ := protected_call recorded ok
  exact ⟨held, secure (t := t) (e := gate t d w e) bound
    (publication bound issued run _) held.2.2.1 trusted ok⟩

end WorkerLease
