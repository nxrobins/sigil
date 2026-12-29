import WorkerRead.Diagnostic

namespace WorkerRead
open Functional.Wasm hiding Bytes Request header invoke
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue WorkerStream WorkerProcess

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

open WorkerStartup

/-- Changing only the classification of retries keeps every outcome.
    This holds at fixed sample times. The time cost of a real sleep is
    observable in later samples. -/
theorem retry_class (s : Schedule) (xs : List Attempt) (a b : Nat → Bool)
    (os : Platform) (f : Flight) :
    (conclude os f (plain (capture a s xs).snapshot)).outcome =
      (conclude os f (plain (capture b s xs).snapshot)).outcome := by
  simp only [process_projection,WorkerRead.projection,Record.project,capture,recover]

def Measured (r : Record) (os : Platform) (f : Flight) : Prop :=
  let d := diagnostic r
  let ys := r.reads.take d.counts.total
  let earlier := r.project (status os f.wait)
  Safe r.snapshot ∧ d.counts.chunks ≤ d.size ∧
  (conclude os f (plain r.snapshot)).outcome = drain [] earlier earlier.parts ∧
  (d.stop ≠ .eof →
    conclude os f (plain r.snapshot) = ⟨plain r.snapshot,[],dropped os f.primary,false⟩) ∧
  d.counts.total ≤ r.reads.length ∧ ahead ys ∧ d.counts = tally {} ys ∧
  r.snapshot.buf = (bytesOf ys).take 4149 ∧ (d.counts.chunks = 0 ↔ d.size = 0)

theorem measured (r os f) : Measured r os f :=
  ⟨bounded r,count_limit r,(process_projection os f r).trans (WorkerRead.projection ..),
    no_poll os f r.snapshot,retained r⟩

/-- Preserve the entire earlier security, cleanup and attainability claim.
    Track both reply paths for any successful invocation, even before
    imposing the additional assumptions needed for authenticity. -/
def AtRead (d : Endpoint) (r : Binding.Record) (host : Bytes) (records : List Digest) : Prop :=
  AtProcess d r host records ∧
  (∀ rs os f, Measured rs os f) ∧
  (∀ (p : Program) c z nonce u child answer,
    Both d p c z nonce u child answer ↔ PairedReads d p c z nonce u child answer) ∧
  ∀ (a : Entry) t (p : Program) z (u : Path) w e (c : Call) g nonce (child : Path) ns,
    let actual := {c with route := a.op.route}
    let result := WorkerStartup.invoke a t d p z u.run w e c g nonce child.run ns
    ((u.response.eof ≠ true ∨ child.response.eof ≠ true ∨
       wall ≤ u.response.eofTime ∨ wall ≤ child.response.eofTime) →
       ∃ why, result = .refused why) ∧
    ∀ answer, result = .returned answer →
      PairedReads d p actual z nonce u child answer ∧
      (prefixBytes (p.build.hash (installFrame d z))).length = 40 ∧
      (reply (p.build.hash (callFrame d actual nonce)) answer).length = 52 + answer.bytes.size

theorem at_read {d : Endpoint} {r : Binding.Record} {host : Bytes}
    (bound : Bound d r host) (records : List Digest) : AtRead d r host records := by
  refine ⟨at_process bound records,measured,fun _ _ _ _ _ _ _ => (same_pair ..).symm,?_⟩
  intro a t p z u w e c g nonce child ns
  exact ⟨need_eof (u := u) (child := child),
    fun _ ok => ⟨both_reads (u := u) (child := child) ok,prefix_size _,reply_length ..⟩⟩

end WorkerRead
