import WorkerStartup.Positive

namespace WorkerStartup
open Functional.Wasm hiding Bytes Request header
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue WorkerStream

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

variable {a : Entry} {t : Approval.Context} {d : Endpoint} {p : Program}
  {z z' : Digest} {u v : Run} {r : Binding.Record} {host : Bytes}

/-- Match public transport classes. There is no premise equating the
    two responses or their request digests. -/
def classOf : Outcome → Nat
  | .failed => 0
  | .deadline => 1
  | .received _ => 2

def normalized (s : Dispatch) (kind : Nat) : Fault :=
  if !s.auth then rejected else
  if kind = 0 then rejected else
  if kind = 1 then deadline else test s.again

theorem normalized_reply (bound : Bound d r host) (s : Dispatch)
    (p : Program) (z : Digest) (u : Run) :
    checkReply (p.build.hash (wire (packet d z .install))) s (replyTo d p z u) =
      normalized s (classOf (replyTo d p z u)) := by
  cases h : replyTo d p z u with
  | failed => simp [checkReply,normalized,classOf]
  | deadline => simp [checkReply,normalized,classOf]
  | received bs =>
    have ack := (acknowledgement bound ((transport_iff ..).mp h)).2.1
    rw [(WorkerReply.install_iff ..).mp ack]
    simp [checkReply,normalized,classOf]

theorem same_trace (bound : Bound d r host)
    (pair : classOf (replyTo d p z u) = classOf (replyTo d p z' v)) (a t) :
    run a t d p z u = run a t d p z' v := by
  simp only [run,plan,normalized_reply bound,pair]

theorem paired (bound : Bound d r host)
    (pair : classOf (replyTo d p z u) = classOf (replyTo d p z' v))
    {w w' : WorkerLease.Window} {e : Conditions} {c : Call}
    {g g' : Grants} {nonce nonce' : Digest} {child child' : Run} {ns ms : Nat}
    (grants : g = [] ↔ g' = [])
    (flags : (WorkerLease.gate t d w e).reader = (WorkerLease.gate t d w' e).reader ∧
      (WorkerLease.gate t d w e).initialLease = (WorkerLease.gate t d w' e).initialLease ∧
      (WorkerLease.gate t d w e).finalLease = (WorkerLease.gate t d w' e).finalLease)
    (clock : ns < wall ↔ ms < wall)
    (streams : WorkerStream.Sync d p {c with route := a.op.route} nonce nonce' child child') :
    invoke a t d p z u w e c g nonce child ns =
      invoke a t d p z' v w' e c g' nonce' child' ms := by
  unfold invoke
  rw [same_trace bound pair]
  cases (run a t d p z' v).error
  · exact WorkerLease.paired bound grants flags clock streams
  · rfl

end WorkerStartup
