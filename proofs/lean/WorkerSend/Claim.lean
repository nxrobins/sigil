import WorkerSend.Public

namespace WorkerSend
open Functional.Wasm hiding Bytes Request header invoke
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue WorkerStream WorkerProcess

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
open WorkerStartup

def Pair (d : Endpoint) (p : Program) (c : Call) (z nonce : Digest)
    (u child : Path) (answer : Reply) : Prop :=
  let first := installFrame d z
  let next := callFrame d c nonce
  Sent p u first (prefixBytes (p.build.hash first)) ∧
    Sent p child next (reply (p.build.hash next) answer)

theorem pair_iff (d p c z nonce u child answer) :
    Pair d p c z nonce u child answer ↔ Both d p c z nonce u child answer := by
  simp only [Pair,Both,sent_iff]

/-- Substitute the wait status computed by a child ending. No change
    to the admission decision, socket transcript, policy or caller. -/
def ended (u : Path) (k : ExitKind) (s : Writer) : Path :=
  {u with flight := observe u.flight k s}

def Bad (k : ExitKind) (s : Writer) := k ≠ .main ∨ s.phase ≠ .flushed

theorem missed {k s} (bad : Bad k s) (u os) :
    ¬ Reaped os (ended u k s).flight.wait := by
  intro ok
  have := (zero_iff ..).mp (required_exit ok)
  unfold Bad at bad
  tauto

def AtSend (d : Endpoint) (r : Binding.Record) (host : Bytes) (records : List Digest) : Prop :=
  WorkerRead.AtRead d r host records ∧
  (∀ b es n, visible (send b es) n <+: b) ∧
  (∀ b es n sched rr, Drains (send b es) n sched rr →
    ∀ os f k bytes,
    (parent os f k (send b es) rr).outcome = .received bytes ↔
      k = .main ∧ (send b es).phase = .flushed ∧
      Reaped os (observe f k (send b es)).wait ∧ bytes = b) ∧
  (∀ os f k s rr, Bad k s →
    (parent os f k s rr).outcome = .failed ∨ (parent os f k s rr).outcome = .deadline) ∧
  (∀ a b : Bytes, a.length = b.length →
    ∀ es n l right first second,
      Drains (send a es) n l first → Drains (send b es) n right second →
      ∀ os f k, erase (parent os f k (send a es) first) =
        erase (parent os f k (send b es) second)) ∧
  (∀ p c z nonce u child answer, Pair d p c z nonce u child answer ↔
    Both d p c z nonce u child answer) ∧
  ∀ (a : Entry) t (p : Program) z (u : Path) w e (c : Call) g nonce (child : Path) ns,
    let actual := {c with route := a.op.route}
    (∀ answer, WorkerStartup.invoke a t d p z u.run w e c g nonce child.run ns = .returned answer →
      Pair d p actual z nonce u child answer) ∧
    ∀ k s l v, Bad k s ∨ Bad l v →
      ∃ why, WorkerStartup.invoke a t d p z (ended u k s).run w e c g nonce
        (ended child l v).run ns = .refused why

theorem at_send {d : Endpoint} {r : Binding.Record} {host : Bytes}
    (bound : Bound d r host) (records : List Digest) : AtSend d r host records := by
  refine ⟨WorkerRead.at_read bound records,visible_prefix,fun _ _ _ _ _ h => response_iff h,
    bad_exit,fun _ _ eq es n _ _ _ _ => public_end eq es n,pair_iff d,?_⟩
  intro a t p z u w e c g nonce child ns
  refine ⟨fun answer ok => (pair_iff ..).mpr (processes ok),?_⟩
  intro k s l v bad
  apply no_delivery (u := ended u k s) (child := ended child l v)
  exact bad.imp (fun x => missed x _ _) (fun x => missed x _ _)

end WorkerSend
