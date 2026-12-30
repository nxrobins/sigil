import WorkerStartup.Service

namespace WorkerStartup
open Functional.Wasm hiding Bytes Request header
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue WorkerStream

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def normal (d : Endpoint) (hash : HashFrame) (key last : Nat) (route : Route) : Entry where
  op := { routeName := routeName route, route, minimum := last, previous := last
          recovered := .intact key last, unchanged := .intact key last
          committed := .intact key (generation d) }
  release := {}
  dispatch := { before := .intact key (generation d), after := .intact key (generation d) }
  companionPin := hash d.frozen.original.companion
  boundRecords := [hash d.held.record]
  elapsed := 0

variable {t : Approval.Context} {d : Endpoint} {p : Program}
  {r : Binding.Record} {host : Bytes} {last key : Nat} {route : Route}

theorem normal_opening (valid : d.frozen.policy.Valid)
    (enough : fuel d.frozen.policy route = true)
    (range : 0 < key ∧ key < 2^256)
    (newer : last < generation d) (hash : HashFrame) :
    good (opening (normal d hash key last route).op key d.frozen.policy) := by
  have small := valid.2.1
  have old := WorkerLease.intact_good range (Nat.lt_trans newer small)
  have new := WorkerLease.intact_good range small
  have lt : last < d.frozen.policy.generation := newer
  obtain ⟨nonzero,max,limit,lower,upper⟩ := valid
  simp only [normal,opening,good,config,select,acquire,reserve,generation,
    nonzero,max,limit,lower,upper,lt,old,new,enough,test]
  simp

theorem normal_start (bound : Bound d r host) (z : Digest)
    {img setup} (checked : Checked p.pin p.hashImage img) (resources : Installed p.os setup)
    (built : Built p d r)
    (enough : fuel d.frozen.policy route = true)
    (range : 0 < readBE t.domain.val ∧ readBE t.domain.val < 2^256)
    (newer : last < generation d) :
    let a := normal d p.build.hash (readBE t.domain.val) last route
    ∃ u, (run a t d p z u).error = none := by
  obtain ⟨u,got⟩ := attainable_install bound built z checked resources
  intro a
  refine ⟨u,(run_iff ..).mpr ⟨normal_opening bound.valid.1 enough range newer _,?_,?_,?_,by change 0 < wall; decide⟩⟩
  · simp [a,normal,load,good,test,first,Certificate.valid,wall]
  · have current := WorkerLease.intact_good range (show generation d < 2^64 from bound.valid.1.2.1)
    have onWire := (transport_iff ..).mpr got
    simp [a,normal,launch,good,test,current,checkReply,replyTo,onWire,wall]
  · simp [a,normal]

/-- A working setup can both finish startup and return the contracted
    answer to a reader during subsequent retirement. No receipt or
    successful exchange is assumed in either phase. -/
theorem example_call (bound : Bound d r host) (z nonce : Digest)
    {img setup} (checked : Checked p.pin p.hashImage img) (resources : Installed p.os setup)
    {c : Call} {g : Grants} {e : Conditions}
    (enough : fuel d.frozen.policy c.route = true)
    (range : 0 < readBE t.domain.val ∧ readBE t.domain.val < 2^256)
    (newer : last < generation d) (ready : Ready d c g e)
    (rest : e.recheck = none ∧ e.signatureAgain = true ∧ e.finalLease = true ∧ e.onTime = true)
    (works : Works p d r c (expectedReply d.frozen c)) :
    let a := normal d p.build.hash (readBE t.domain.val) last c.route
    let w := WorkerLease.draining (readBE t.domain.val) (generation d)
    ∃ u child, (run a t d p z u).error = none ∧
      w.Recorded (readBE t.domain.val) (generation d) ∧
      invoke a t d p z u w e c g nonce child 0 = .returned (expectedReply d.frozen c) := by
  intro a w
  obtain ⟨u,ok⟩ := normal_start bound z checked resources works.1 enough range newer
  obtain ⟨_,events,_,_,child,done⟩ := WorkerLease.completion bound nonce range newer
    checked resources ready rest works
  refine ⟨u,child,ok,events,?_⟩
  unfold invoke
  change (run a t d p z u).error = none at ok
  rw [ok]
  exact done

end WorkerStartup
