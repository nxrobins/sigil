import Expressions.Air

namespace Expressions

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

namespace Air
open BufferCore (State Event Phase World Heap Regs start put Legal Protected
  invalid assign finish Coupled reduced strip Ty Exit Sections)

theorem exec_legal {xs b s} (ok : Legal xs b s.world) (op : Op) :
    Legal xs b (exec s op).world := by
  cases op with
  | base op => exact BufferCore.exec_legal ok op
  | extra =>
    simp only [exec]
    repeat' split
    all_goals exact ok

theorem ops_legal {xs b s} (ok : Legal xs b s.world) (ops : List Op) :
    Legal xs b (ops.foldl exec s).world := by
  induction ops generalizing s with
  | nil => exact ok
  | cons op ops ih => exact ih (exec_legal ok op)

theorem tick_legal {xs b s} (ok : Legal xs b s.world) (p : Program) :
    Legal xs b (tick p false s).world := by
  unfold tick
  split <;> try exact ok
  split <;> try exact ok
  exact BufferCore.finish_legal (ops_legal ok _) _

theorem all_cuts (p : Program) (xs : Array UInt8) (b n i : Nat) :
    Legal xs b (point p (start xs b) n i).world := by
  have h : Legal xs b (runAt p.meter false n (start xs b)).world := by
    induction n with
    | zero => exact .start
    | succ n ih => rw [run_more]; exact tick_legal ih _
  unfold point atOp
  split <;> try exact h
  split <;> try exact h
  exact ops_legal h _

theorem extra_same (s : State) (o : Extra) (x y z : Nat) :
    (exec s (.extra o x y z)).world = s.world := by
  simp only [exec]
  repeat' split
  all_goals rfl

theorem extra_less (s : State) (o : Extra) (x y z gap : Nat) :
    exec (reduced gap s) (.extra o x y z) = reduced gap (exec s (.extra o x y z)) := by
  simp only [reduced,exec]
  repeat' split
  all_goals rfl

theorem op_cost {gap s t} (h : Coupled gap s t) (op : Op) :
    Coupled gap (exec s op) (exec t op) := by
  cases op with
  | base a => exact BufferCore.exec_coupled h a
  | extra o x y z =>
    unfold Coupled at h ⊢
    rw [extra_same,extra_same]
    split at h
    · rename_i ok
      subst t
      rw [if_pos ok,extra_less]
    · rename_i low
      rw [if_neg low]
      exact ⟨by simp [exec,h.1],h.2⟩

theorem list_cost {gap s t} (h : Coupled gap s t) (ops : List Op) :
    Coupled gap (ops.foldl exec s) (ops.foldl exec t) := by
  induction ops generalizing s t with
  | nil => exact h
  | cons op ops ih => exact ih (op_cost h op)

theorem frozen {s : State} (h : s.phase = .refused) (ops : List Op) :
    ops.foldl exec s = s := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    have same : exec s op = s := by cases op <;> simp [exec,BufferCore.exec,h]
    rw [List.foldl_cons,same,ih]

theorem tick_cost {gap s t} (h : Coupled gap s t) (p : Program) :
    Coupled gap (tick p false s) (tick p false t) := by
  by_cases ok : gap ≤ s.world.fuel
  · have eq := (if_pos ok).mp h
    have ph : t.phase = s.phase := by rw [eq]; rfl
    unfold tick
    rw [ph]
    split <;> try exact h
    split
    · exact BufferCore.finish_coupled (list_cost h _) _
    · simp [Coupled,invalid,ok,eq,reduced]
  · have halt : t.phase = .refused := ((if_neg ok).mp h).1
    have fixed : tick p false t = t := by simp [tick,halt]
    rw [fixed]
    unfold tick
    split <;> try exact h
    split
    · rename_i a _
      have same : finish (a.ops.foldl exec t) a.exit = t := by
        rw [frozen halt]; simp [finish,halt]
      have next := BufferCore.finish_coupled (list_cost h a.ops) a.exit
      rw [same] at next
      exact next
    · simpa only [Coupled,invalid,if_neg ok] using h

theorem run_cost {gap s t} (h : Coupled gap s t) (p : Program) (n : Nat) :
    Coupled gap (runAt p false n s) (runAt p false n t) := by
  induction n generalizing s t with
  | zero => exact h
  | succ n ih => exact ih (tick_cost h p)

theorem cut_cost {gap s t} (h : Coupled gap s t) (p : Program) (i : Nat) :
    Coupled gap (atOp p s i) (atOp p t i) := by
  by_cases ok : gap ≤ s.world.fuel
  · have eq := (if_pos ok).mp h
    have ph : t.phase = s.phase := by rw [eq]; rfl
    unfold atOp
    rw [ph]
    split <;> try exact h
    split
    · exact list_cost h _
    · simp [Coupled,invalid,ok,eq,reduced]
  · have halt : t.phase = .refused := ((if_neg ok).mp h).1
    have fixed : atOp p t i = t := by simp [atOp,halt]
    rw [fixed]
    unfold atOp
    split <;> try exact h
    split
    · rename_i a _
      have same := list_cost h (a.ops.take i)
      rw [frozen halt] at same
      exact same
    · simpa only [Coupled,invalid,if_neg ok] using h

theorem compare_credits (p : Program) (xs : Array UInt8) {k b : Nat} (h : b ≤ k) (n i) :
    Coupled (k-b) (point p (start xs k) n i) (point p (start xs b) n i) := by
  have init : Coupled (k-b) (start xs k) (start xs b) := by
    simp [Coupled,reduced,start,World.start,show k-(k-b) = b by omega]
  exact cut_cost (run_cost init _ n) _ i

end Air

end Expressions
