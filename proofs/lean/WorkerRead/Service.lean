import WorkerRead.Channel

namespace WorkerRead
open Functional.Wasm hiding Bytes Request header invoke
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue WorkerStream WorkerProcess

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def Reported (os : Platform) (f : Flight) (r : Record) (wire : Bytes) : Prop :=
  r.snapshot = ⟨wire,tally {} r.reads,.eof⟩ ∧
  r.snapshot.counts.total = r.reads.length ∧
  (∀ ys, ys <+: r.reads → (scan {} ys).reason = .waiting ∧
    (scan {} ys).buf <+: wire ∧ (scan {} ys).counts.total = ys.length) ∧
  (∀ a ∈ r.reads, a.attempt.bytes = [] → a.part = .blocked ∨ a.part = .interrupted) ∧
  r.lastCheck < wall ∧ r.eof = true ∧ Reaped os f.wait ∧
  conclude os f (plain r.snapshot) = confirmed os f wire

theorem report_iff (os : Platform) (f : Flight) (r : Record) (wire : Bytes) :
    Reported os f r wire ↔ (conclude os f (plain r.snapshot)).outcome = .received wire := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,eq⟩
    rw [eq]
    rfl
  · intro success
    obtain ⟨snap,n,pref⟩ := exact_count success
    obtain ⟨_,time,eof,_,done⟩ := (closed_iff ..).mp success
    refine ⟨snap,n,pref,fun a _ => retry_only a,time,eof,done,?_⟩
    rw [snap]
    exact clean_trace os f wire done

/-- The receipt comes from the model of the child. For every split
    between the two retry classes, all prefix observations track the
    same reply. No assumption about the reply or the retry count. -/
def Traced (p : Program) (u : Path) (frame wire : Bytes) : Prop :=
  FinishedProcess p u frame wire ∧
  ∃ receipt parts, handle (core p u.run) frame = some receipt ∧
    receipt.response = wire ∧ channel .response receipt.response u.response = .ok parts ∧
    ∀ sleep, Reported p.os u.flight (capture sleep u.response parts) wire

theorem traced_iff (p u frame wire) :
    Traced p u frame wire ↔ FinishedProcess p u frame wire := by
  refine ⟨And.left,fun done => ⟨done,?_⟩⟩
  obtain ⟨passes,receipt,out,bytes⟩ :=
    (exchange_iff ..).mp ((confirmed_iff ..).mp done)
  obtain ⟨parts,closed⟩ := passes.responseParts
  have ok : channel .response receipt.response u.response = .ok parts := by
    rw [bytes]
    exact (channel_iff ..).mpr closed
  refine ⟨receipt,parts,out,bytes,ok,fun sleep => ?_⟩
  rw [report_iff,(observed ok sleep p.os u.flight).2.2,bytes,← erased]
  exact (complete_exit ..).mpr ⟨done.1,rfl⟩

def PairedReads (d : Endpoint) (p : Program) (c : Call) (z nonce : Digest)
    (u child : Path) (answer : Reply) : Prop :=
  let first := installFrame d z
  let next := callFrame d c nonce
  Traced p u first (prefixBytes (p.build.hash first)) ∧
    Traced p child next (reply (p.build.hash next) answer)

theorem same_pair (d p c z nonce u child answer) :
    PairedReads d p c z nonce u child answer ↔ Both d p c z nonce u child answer := by
  simp only [PairedReads,Both,traced_iff]

open WorkerStartup
variable {a : Entry} {t : Approval.Context} {d : Endpoint}
    {p : Program} {z nonce : Digest} {u child : Path} {w : WorkerLease.Window}
    {e : Conditions} {c : Call} {g : Grants} {ns : Nat} {answer : Reply}

theorem both_reads
    (ok : WorkerStartup.invoke a t d p z u.run w e c g nonce child.run ns = .returned answer) :
    PairedReads d p {c with route := a.op.route} z nonce u child answer :=
  (same_pair ..).mpr (processes ok)

theorem need_eof
    (absent : u.response.eof ≠ true ∨ child.response.eof ≠ true ∨
      wall ≤ u.response.eofTime ∨ wall ≤ child.response.eofTime) :
    ∃ why, WorkerStartup.invoke a t d p z u.run w e c g nonce child.run ns = .refused why := by
  cases result : WorkerStartup.invoke a t d p z u.run w e c g nonce child.run ns with
  | refused why => exact ⟨_,rfl⟩
  | returned ans =>
    obtain ⟨⟨_,_,_,_,_,first,_⟩,⟨_,_,_,_,_,next,_⟩⟩ :=
      both_reads (u := u) (child := child) result
    obtain ⟨_,_,one,h1⟩ := faithful first
    obtain ⟨_,_,two,h2⟩ := faithful next
    have l := (h1 rfl).1
    have r := (h2 rfl).1
    grind

end WorkerRead
