import ExpressionTyped.Outcome

namespace ExpressionTyped
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase put finish Legal Protected Exit word base
  invalid assign Bin Sections)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

open ExpressionCompiler (terminal_choice denied_heap no_fault replayHeap recover_heap)
open BufferCore (reduced strip spent Coupled)

-- Logs are newest first. There may already be private writes before
-- the first failed charge. Between any two ordered cuts, later steps
-- can extend the history but never erase or reorder the earlier part.
def Before (s t : State) := ∃ more, t.world.log = more ++ s.world.log

theorem Before.refl (s) : Before s s := ⟨[],rfl⟩

theorem Before.trans {a b c} (h : Before a b) (k : Before b c) : Before a c := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := k
  exact ⟨v++u,by rw [hv,hu,List.append_assoc]⟩

theorem extended (s : State) (op : Op) : Before s (exec s op) := by
  cases op with
  | extra => exact ⟨[],by rw [extra_same];rfl⟩
  | base o =>
    cases o <;> simp only [exec,BufferCore.exec]
    all_goals repeat' split
    all_goals first
      | exact ⟨[],rfl⟩
      | exact ⟨[.debit],rfl⟩
      | exact ⟨[.refused],rfl⟩
      | exact ⟨[.alloc _ _],rfl⟩
      | exact ⟨[.write _ _],rfl⟩
      | exact ⟨[.read _ _],rfl⟩

theorem block_ops (s : State) (ops : List Op) : Before s (ops.foldl exec s) := by
  induction ops generalizing s with
  | nil => exact .refl _
  | cons a l ih => exact (extended s a).trans (ih _)

theorem exit_log (s : State) (e : Exit) : Before s (finish s e) := by
  cases e <;> simp only [finish]
  all_goals repeat' split
  all_goals first | exact ⟨[],rfl⟩ | exact ⟨[.returned _],rfl⟩

theorem cut_order (p : Expressions.Air.Program) (s : State) (i : Nat) :
    Before s (atOp p s i) ∧ Before (atOp p s i) (tick p false s) := by
  unfold atOp tick
  cases ph : s.phase <;> try exact ⟨.refl _,.refl _⟩
  rename_i j
  dsimp only
  cases z : p.blocks[j]? with
  | none => exact ⟨.refl _,⟨[],rfl⟩⟩
  | some b =>
    refine ⟨block_ops _ _,?_⟩
    have q : b.ops.foldl exec s =
        (b.ops.drop i).foldl exec ((b.ops.take i).foldl exec s) := by
      rw [←List.foldl_append,List.take_append_drop]
    change Before _ (finish (b.ops.foldl exec s) b.exit)
    rw [q]
    exact (block_ops _ _).trans (exit_log _ _)

theorem steps_log (p : Expressions.Air.Program) (s : State) (n : Nat) :
    Before s (runAt p false n s) := by
  induction n generalizing s with
  | zero => exact .refl _
  | succ n ih =>
    have h := cut_order p s 0
    exact (h.1.trans h.2).trans (ih _)

theorem final_log (g) {xs : Array UInt8} (h : xs.size ≤ bound) (b k i) :
    Before (atOp (reference g).meter (trace g xs b k) i) (trace g xs b (cap g xs)) := by
  have reach : Before (atOp (reference g).meter (trace g xs b k) i)
      (trace g xs b (k+1+cap g xs)) := by
    unfold trace
    rw [run_more,run_more]
    exact (cut_order _ _ i).2.trans (steps_log _ _ _)
  rw [Nat.add_comm,done_later (stabilized g h b)] at reach
  exact reach

theorem op_exposure (s : State) (o : Op) : readBack (exec s o) = readBack s := by
  cases o with
  | extra =>
    simp only [exec];repeat' split
    all_goals first | rfl | simp_all [readBack,invalid]
  | base op =>
    cases op <;> simp only [exec,BufferCore.exec]
    all_goals repeat' split
    all_goals first | rfl | simp_all [readBack,assign,invalid]

theorem cut_exposure (p : Expressions.Air.Program) (s : State) (i : Nat) :
    readBack (atOp p s i) = readBack s := by
  have stable (ops : List Op) (a : State) : readBack (ops.foldl exec a) = readBack a := by
    induction ops generalizing a with
    | nil => rfl
    | cons o l ih => rw [List.foldl_cons,ih,op_exposure]
  unfold atOp
  split <;> try rfl
  split
  · exact stable _ _
  simp_all [readBack,invalid]

end ExpressionTyped
