import WorkerProcess.Ownership
import WorkerStartup.Claim

namespace WorkerProcess
open Functional.Wasm hiding Bytes Request header invoke
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue WorkerStream

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

open WorkerStartup

variable {a : Entry} {t : Approval.Context} {d : Endpoint} {p : Program}
  {z nonce : Digest} {r : Binding.Record} {host : Bytes}
  {w : WorkerLease.Window} {e : Conditions} {c : Call} {g : Grants}
  {ns : Nat} {answer : Reply}

def installFrame (d : Endpoint) (z : Digest) := wire (packet d z .install)
def callFrame (d : Endpoint) (c : Call) (nonce : Digest) :=
  wire (packet d nonce (invocation c))

theorem installation {u : Run} (issued : (WorkerStartup.run a t d p z u).error = none) :
    Received (installFrame d z) (exchange p u (installFrame d z))
      (prefixBytes (p.build.hash (installFrame d z))) := by
  obtain ⟨_,_,launchedOK,_,_⟩ := (run_iff ..).mp issued
  have ack := ((reply_iff ..).mp (launched launchedOK).2.2.2.2.1).2.2
  exact (transport_iff ..).mp ack

theorem invocation_bytes {u child : Run}
    (yes : invoke a t d p z u w e c g nonce child ns = .returned answer) :
    (WorkerStartup.run a t d p z u).error = none ∧
    let frame := callFrame d {c with route := a.op.route} nonce
    Received frame (exchange p child frame) (reply (p.build.hash frame) answer) := by
  unfold invoke at yes
  cases eq : (WorkerStartup.run a t d p z u).error with
  | some err => rw [eq] at yes; contradiction
  | none =>
    rw [eq] at yes
    exact ⟨rfl,((accepted ..).mp yes).2.1.2.2⟩

def Both (d : Endpoint) (p : Program) (c : Call) (z nonce : Digest)
    (u child : Path) (answer : Reply) : Prop :=
  let first := installFrame d z
  let next := callFrame d c nonce
  FinishedProcess p u first (prefixBytes (p.build.hash first)) ∧
    FinishedProcess p child next (reply (p.build.hash next) answer)

theorem processes {u child : Path}
    (yes : invoke a t d p z u.run w e c g nonce child.run ns = .returned answer) :
    Both d p {c with route := a.op.route} z nonce u child answer := by
  obtain ⟨issued,called⟩ := invocation_bytes yes
  exact ⟨(confirmed_iff ..).mpr (installation issued),(confirmed_iff ..).mpr called⟩

/-- No assumption about signatures, request validity or worker health
    is needed for this safety direction. A successful call cannot lack
    either cleanup or return bytes different from its declared response. -/
theorem no_delivery {u child : Path}
    (bad : ¬ Reaped p.os u.flight.wait ∨ ¬ Reaped p.os child.flight.wait) :
    ∃ why, invoke a t d p z u.run w e c g nonce child.run ns = .refused why := by
  cases eq : invoke a t d p z u.run w e c g nonce child.run ns with
  | refused why => exact ⟨_,rfl⟩
  | returned ans =>
    have ok := processes (u := u) (child := child) eq
    exact (bad.elim (fun h => h ok.1.1) (fun h => h ok.2.1)).elim

theorem attainable_both (bound : Bound d r host)
    (records : List Digest) (z nonce : Digest) {last : Nat} {img setup}
    (image : Checked p.pin p.hashImage img) (resources : Installed p.os setup)
    (enough : fuel d.frozen.policy c.route = true)
    (range : 0 < readBE t.domain.val ∧ readBE t.domain.val < 2^256)
    (newer : last < generation d) (ready : Ready d c g e)
    (rest : e.recheck = none ∧ e.signatureAgain = true ∧ e.finalLease = true ∧ e.onTime = true)
    (works : Works p d r c (expectedReply d.frozen c))
    (mem : p.build.hash d.held.record ∈ records) :
    let op := {(normal d p.build.hash (readBE t.domain.val) last c.route) with boundRecords := records}
    let win := WorkerLease.draining (readBE t.domain.val) (generation d)
    ∃ u child : Path,
      invoke op t d p z u.run win e c g nonce child.run 0 = .returned (expectedReply d.frozen c) ∧
      Both d p c z nonce u child (expectedReply d.frozen c) := by
  intro op win
  obtain ⟨u,child,issued,_,result⟩ := ((at_startup bound records).2 t p z nonce).2.2.2.1
    last img setup c g e image resources enough range newer ready rest works mem
  have first := ((exchange_iff ..).mp (installation issued)).1.exit
  have lastOK := ((exchange_iff ..).mp (invocation_bytes result).2).1.exit
  have ok : invoke op t d p z (expand u).run win e c g nonce (expand child).run 0 =
      .returned (expectedReply d.frozen c) := by
    rw [expand_clean first,expand_clean lastOK]
    exact result
  exact ⟨_,_,ok,processes (u := expand u) (child := expand child) ok⟩

end WorkerProcess
