import ActorBatches.Retention

namespace ActorBatches
open ActorTransfer

/-- Traverse both spines in lockstep. In particular, avoid recursive
    equality proofs over large retained logs and a full mailbox. -/
def pairwise (cmp : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | x::xs, y::ys => if cmp x y then pairwise cmp xs ys else false
  | _, _ => false

theorem pairwise_iff {α} (cmp : α → α → Bool)
    (eq : ∀ a b, cmp a b = true ↔ a = b) (xs ys) :
    pairwise cmp xs ys = true ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [pairwise]
  | cons x xs ih => cases ys <;> simp [pairwise,eq,ih]

def same [DecidableEq α] (xs ys : List α) := pairwise (fun a b => decide (a=b)) xs ys

theorem same_iff [DecidableEq α] (xs ys : List α) : same xs ys = true ↔ xs = ys :=
  pairwise_iff _ (by simp) _ _

def equalTurn : Receipt → Receipt → Bool
  | .submission a e, .submission b f => decide (a=b ∧ e=f)
  | .drained m es a, .drained n fs b => decide (m=n ∧ a=b) && same es fs
  | _,_ => false

theorem same_turn (x y) : equalTurn x y = true ↔ x = y := by
  cases x <;> cases y <;> simp [equalTurn,same_iff,and_assoc,and_comm]

def equalService (s t : Service) : Bool :=
  decide (s.ledger = t.ledger ∧ s.parent = t.parent ∧ s.count = t.count ∧
    s.balance = t.balance ∧ s.restarts = t.restarts) && same s.queue t.queue

theorem same_service (s t) : equalService s t = true ↔ s = t := by
  cases s; cases t; simp [equalService,same_iff,and_assoc]

def equalLog (a b : Log) : Bool :=
  decide (a.lost = b.lost) && same a.retained b.retained

theorem same_log (a b) : equalLog a b = true ↔ a = b := by
  cases a;cases b;simp [equalLog,same_iff]

end ActorBatches
