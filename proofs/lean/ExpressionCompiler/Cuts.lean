import ExpressionCompiler.Loop

namespace ExpressionCompiler
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase start assign finish Legal Protected Exit word base)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

open BufferCore (strip)

-- Replay precisely the writes and bump operations of a newest-first log.
def replayHeap (xs : Array UInt8) : List Event → Heap
  | [] => Heap.start xs
  | .alloc _ n :: prev =>
    let h := replayHeap xs prev
    {h with top := h.top + n}
  | .write a v :: prev => (replayHeap xs prev).write a v
  | _ :: prev => replayHeap xs prev

theorem recover_heap {xs b w} (h : Legal xs b w) :
    w.heap = replayHeap xs w.log := by
  induction h with
  | start => rfl
  | reserve _ ok ih =>
    unfold Heap.reserve at ok
    split at ok
    · cases ok; simp only [World.grow,replayHeap,←ih]
    contradiction
  | write _ _ ih => simp only [World.store,replayHeap,←ih]
  | read _ _ ih | paid _ _ ih | denied _ _ ih | sent _ ih => exact ih

theorem run_legal (g xs b n) : Legal xs b (trace g xs b n).world := by
  induction n with
  | zero => exact .start
  | succ n h =>
    unfold trace
    rw [run_more]
    exact tick_legal h _

theorem terminal_choice {g xs cost clocked} (valid : Instance g xs cost clocked)
    (b n : Nat) (stopped : Ended (trace g xs b n)) :
    (cost ≤ b ∧ readBack (trace g xs b n) = some (spec g xs)) ∨
      (b < cost ∧ (trace g xs b n).phase = .refused) := by
  have eq := done_later stopped clocked
  rw [Nat.add_comm] at eq
  rw [←eq]
  by_cases enough : cost ≤ b
  · have a := valid.funded b enough n
    rw [a.1]
    exact .inl ⟨enough,a.2.2.2⟩
  exact .inr ⟨by omega,(valid.short b (by omega) n).1⟩

theorem inactive {s : State} (endAt : Ended s) (ops : List Op) (exit : Exit) :
    finish (ops.foldl exec s) exit = s := by
  have f : ops.foldl exec s = s := by
    induction ops with
    | nil => rfl
    | cons o os ih =>
      have t : exec s o = s := by
        cases o <;> cases e : s.phase <;> try simp [exec,BufferCore.exec,e]
        all_goals exact (endAt _ e).elim
      rw [List.foldl_cons,t,ih]
  rw [f]
  unfold finish
  cases e : s.phase <;> try rfl
  exact (endAt _ e).elim

theorem cut_stops (p : Program) (s : State) (i : Nat) (ended : Ended (atOp p s i)) :
    tick p false s = atOp p s i := by
  unfold tick atOp at *
  cases ph : s.phase <;> try rfl
  rename_i k
  dsimp only
  cases atK : p.blocks[k]? with
  | none => rfl
  | some block =>
    simp only [ph,atK] at ended
    change finish (block.ops.foldl exec s) block.exit = _
    have eq : block.ops.foldl exec s =
        (block.ops.drop i).foldl exec ((block.ops.take i).foldl exec s) := by
      rw [←List.foldl_append,List.take_append_drop]
    rw [eq]
    exact inactive ended _ _

theorem no_fault {g xs cost clocked} (valid : Instance g xs cost clocked) (b n i) :
    let s := point (reference g) (start xs b) n i
    s.phase ≠ .invalid ∧ s.phase ≠ .noSpace := by
  intro s
  by_cases endAt : Ended s
  · have eq : trace g xs b (n+1) = s := by
      rw [trace,run_more]
      exact cut_stops _ _ _ endAt
    rw [←eq]
    rw [←eq] at endAt
    rcases terminal_choice valid b (n+1) endAt with good|short
    · have out := good.2
      constructor <;> intro e <;> simp [readBack,e] at out
    simp [short.2]
  unfold Ended at endAt
  constructor <;> intro e <;> apply endAt <;> simp [e]

theorem denied_heap {g xs cost clocked} (valid : Instance g xs cost clocked)
    {b} (short : b < cost) (k : Nat) :
    let funded := trace g xs cost clocked
    let low := trace g xs b (clocked+k)
    low.world.heap = replayHeap xs (strip (cost-b) funded.world.log) ∧
      BufferCore.spent (strip (cost-b) funded.world.log) = b ∧ readBack low = none := by
  intro funded low
  obtain ⟨ph,zero,log⟩ := valid.short b short k
  have legal := run_legal g xs b (clocked+k)
  have balance := (BufferCore.protected_world valid.inDomain legal).balance
  rw [zero,log,Nat.zero_add] at balance
  have recovered := recover_heap legal
  rw [log] at recovered
  exact ⟨recovered,balance,by unfold low;simp [readBack,ph]⟩

end ExpressionCompiler
