import Codec.Safety

namespace Codec.Air

-- Newest events come first. Keep everything strictly before the last
-- 'n' debits, retaining all earlier memory and helper effects.
def strip : Nat → List Event → List Event
  | 0,log => log
  | _+1,[] => []
  | n+1,.debit::tail => strip n tail
  | n+1,_::tail => strip (n+1) tail

def reduced (gap : Nat) (s : State) : State :=
  {s with world.credit := s.world.credit-gap}

def Coupled (gap : Nat) (s u : State) :=
  if gap ≤ s.world.credit then u = reduced gap s
  else u.phase = .exhausted ∧ u.world.credit = 0 ∧
    u.world.log = .refused :: strip (gap-s.world.credit) s.world.log

set_option maxHeartbeats 1000000

theorem past {gap : Nat} {s : State} (h : s.world.credit < gap) (call : Target) (o : Op) :
    let w := (act call s o).world
    w.credit < gap ∧ strip (gap-w.credit) w.log = strip (gap-s.world.credit) s.world.log := by
  have d : gap-s.world.credit = gap-s.world.credit-1+1 := by omega
  unfold act
  repeat' first | split | dsimp only [charge]
  all_goals try dsimp only [fault]
  all_goals first
    | exact ⟨h,rfl⟩
    | rw [d]; exact ⟨h,rfl⟩
    | rw [show gap-(s.world.credit-1) = gap-s.world.credit+1 by omega]
      exact ⟨by omega,rfl⟩

theorem coupled_op {gap s u} (h : Coupled gap s u) (call : Target) (o : Op) :
    Coupled gap (act call s o) (act call u o) := by
  unfold Coupled at h ⊢
  split at h
  · subst u
    unfold act
    simp only [reduced,charge,Store.base]
    repeat' split
    all_goals try dsimp only [fault,reduced] at *
    all_goals first
      | contradiction
      | rfl
      | omega
      | rw [show s.world.credit-gap-1 = s.world.credit-1-gap by omega]
      | rw [show gap-(s.world.credit-1) = 1 by omega]; simp [strip]; assumption
  · rename_i low
    obtain ⟨less,eq⟩ := past (Nat.lt_of_not_ge low) call o
    rw [if_neg (by omega)]
    have stop : act call u o = u := by simp [act,h.1]
    rw [stop,eq]
    exact h

theorem coupled_finish {gap s u} (h : Coupled gap s u) (e : Exit) :
    Coupled gap (finish s e) (finish u e) := by
  unfold Coupled at h ⊢
  split at h
  · subst u
    unfold finish
    dsimp only [reduced]
    repeat' split
    all_goals try dsimp only [fault,reduced] at *
    all_goals first | rfl | omega
  · rename_i low
    have stop : finish u e = u := by simp [finish,h.1]
    rw [stop]
    have d : gap-s.world.credit = gap-s.world.credit-1+1 := by omega
    unfold finish
    repeat' split
    all_goals try simp only [fault]
    all_goals first | exact h | contradiction | rw [d] at h ⊢; exact h

theorem coupled_ops {gap s u} (h : Coupled gap s u) (call : Target) (ops : List Op) :
    Coupled gap (ops.foldl (perform call false) s) (ops.foldl (perform call false) u) := by
  induction ops generalizing s u with
  | nil => exact h
  | cons o _ ih => exact ih (coupled_op h call o)

theorem coupled_block {gap s u} (h : Coupled gap s u) (call : Target) (b : Block) :
    Coupled gap (block call false s b) (block call false u b) :=
  coupled_finish (coupled_ops h call b.ops) b.exit

theorem fixed {s : State} (stop : s.phase = .exhausted) (call : Target) (b : Block) :
    block call false s b = s := by
  have same (ops : List Op) : ops.foldl (perform call false) s = s := by
    induction ops with
    | nil => rfl
    | cons op _ ih => rw [List.foldl_cons,show perform call false s op = s by
                            simp [perform,act,stop],ih]
  simp only [block,same,finish,stop]

theorem coupled_step {gap s u} (h : Coupled gap s u) (call : Target) (p : Fn) :
    Coupled gap (step call false p s) (step call false p u) := by
  by_cases paid : gap ≤ s.world.credit
  · have eq := (if_pos paid).mp h
    have ph : u.phase = s.phase := by rw [eq]; rfl
    unfold step
    rw [ph]
    split <;> try exact h
    split
    · exact coupled_block h call _
    · simp [Coupled,fault,paid,eq,reduced]
  · have stop : u.phase = .exhausted := ((if_neg paid).mp h).1
    rw [show step call false p u = u by simp [step,stop]]
    unfold step
    split <;> try exact h
    split
    · rename_i _ b _
      simpa only [fixed stop] using coupled_block h call b
    · exact (if_neg paid).mpr ((if_neg paid).mp h)

theorem coupled_run {gap s u} (h : Coupled gap s u) (call : Target) (p : Fn) (k : Nat) :
    Coupled gap (run call false p k s) (run call false p k u) := by
  induction k generalizing s u with
  | zero => exact h
  | succ k ih => exact ih (coupled_step h call p)

def reached (t : Tool) (xs : Array Byte) (b k : Nat) :=
  run (real t) false (entry t).meter k (begin xs b)

theorem comparison (t : Tool) (xs : Array Byte) (k high low : Nat) (le : low ≤ high) :
    Coupled (high-low) (reached t xs high k) (reached t xs low k) := by
  apply coupled_run
  simp [Coupled,reduced,begin,show high-(high-low) = low by omega]

theorem first_unpaid (t : Tool) (xs : Array Byte) (k high low : Nat) (le : low ≤ high)
    (due : low < spent (reached t xs high k).world.log) :
    let s := reached t xs high k
    let u := reached t xs low k
    u.phase = .exhausted ∧ u.world.credit = 0 ∧
      u.world.log = .refused :: strip (spent s.world.log-low) s.world.log := by
  have h := comparison t xs k high low le
  have cap : (reached t xs high k).world.credit + spent (reached t xs high k).world.log = high := by
    unfold reached
    rw [agree]
    exact (run_ok _ _ _ (t := t) (xs := xs) (b := high) (by simp [Allowed,begin,spent])).2.1
  unfold Coupled at h
  rw [if_neg (by omega),show high-low-(reached t xs high k).world.credit =
    spent (reached t xs high k).world.log-low by omega] at h
  exact h

end Codec.Air
