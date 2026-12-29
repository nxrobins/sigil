import BufferCore.Safety

namespace BufferCore

/-- Remove events through the d most recent payments. Newest comes first.
    In particular the cut retains the effect just before the denied charge. -/
def strip : Nat → List Event → List Event
  | 0,log => log
  | _+1,[] => []
  | d+1,.debit :: tail => strip d tail
  | d+1,_ :: tail => strip (d+1) tail

def reduced (gap : Nat) (s : State) : State :=
  {s with world := {s.world with fuel := s.world.fuel-gap}}

def Coupled (gap : Nat) (s t : State) : Prop :=
  if gap ≤ s.world.fuel then t = reduced gap s
  else t.phase = .refused ∧ t.world.fuel = 0 ∧
    t.world.log = .refused :: strip (gap-s.world.fuel) s.world.log

theorem strip_exec {gap : Nat} {s : State} (h : s.world.fuel < gap) (op : Op) :
    let w := (exec s op).world
    w.fuel < gap ∧ strip (gap-w.fuel) w.log = strip (gap-s.world.fuel) s.world.log := by
  have d : gap - s.world.fuel = (gap-s.world.fuel-1)+1 := by omega
  cases op <;> simp only [exec]
  all_goals repeat' split
  all_goals simp only [assign,invalid,World.pay,World.refuse,World.grow,World.load,World.store]
  all_goals first
    | exact ⟨h,True.intro⟩
    | exact ⟨h,rfl⟩
    | rw [d]; exact ⟨h,rfl⟩
    | rw [show gap-(s.world.fuel-1) = gap-s.world.fuel+1 by omega]; exact ⟨by omega,rfl⟩

theorem strip_finish {gap : Nat} {s : State} (h : s.world.fuel < gap) (e : Exit) :
    let w := (finish s e).world
    w.fuel < gap ∧ strip (gap-w.fuel) w.log = strip (gap-s.world.fuel) s.world.log := by
  have d : gap - s.world.fuel = (gap-s.world.fuel-1)+1 := by omega
  cases e <;> simp only [finish]
  all_goals repeat' split
  all_goals first | exact ⟨h,rfl⟩ | simp only [World.send]; rw [d]; exact ⟨h,rfl⟩

theorem exec_coupled {gap s t} (h : Coupled gap s t) (op : Op) :
    Coupled gap (exec s op) (exec t op) := by
  unfold Coupled at h ⊢
  split at h
  · rename_i enough
    subst t
    cases op <;> simp only [exec,reduced]
    all_goals repeat' first | split
    all_goals simp only [assign,invalid,World.pay,World.refuse,World.grow,World.load,World.store] at *
    all_goals
      first
      | rfl
      | omega
      | rw [show s.world.fuel-gap-1 = s.world.fuel-1-gap by omega]
      | rw [show gap - (s.world.fuel-1) = 1 by omega]; simp [strip]; assumption
  · rename_i low
    obtain ⟨less,eq⟩ := strip_exec (Nat.lt_of_not_ge low) op
    rw [if_neg (by omega)]
    have stop : exec t op = t := by simp [exec,h.1]
    rw [stop,eq]
    exact h

theorem finish_coupled {gap s t} (h : Coupled gap s t) (e : Exit) :
    Coupled gap (finish s e) (finish t e) := by
  unfold Coupled at h ⊢
  split at h
  · rename_i enough
    subst t
    cases e <;> simp only [finish,reduced]
    all_goals repeat' split
    all_goals first | rfl | simp [World.send,invalid] at *; omega
  · rename_i low
    obtain ⟨less,eq⟩ := strip_finish (Nat.lt_of_not_ge low) e
    rw [if_neg (by omega)]
    have stop : finish t e = t := by simp [finish,h.1]
    rw [stop,eq]
    exact h


theorem ops_coupled {gap s t} (h : Coupled gap s t) (ops : List Op) :
    Coupled gap (ops.foldl exec s) (ops.foldl exec t) := by
  induction ops generalizing s t with
  | nil => exact h
  | cons op _ ih => exact ih (exec_coupled h op)

theorem block_coupled {gap s t} (h : Coupled gap s t) (b : Block) (m : Bool) :
    Coupled gap (block m s b) (block m t b) := by
  unfold block
  dsimp only
  split
  · exact finish_coupled (exec_coupled (ops_coupled h _) _) _
  · exact finish_coupled (ops_coupled h _) _

theorem block_stopped {s : State} (h : s.phase = .refused) (b : Block) (m : Bool) :
    block m s b = s := by
  have inactive (ops : List Op) : ops.foldl exec s = s := by
    induction ops with
    | nil => rfl
    | cons o _ ih =>
      have : exec s o = s := by simp [exec,h]
      rw [List.foldl_cons,this,ih]
  unfold block
  simp only [inactive]
  split <;> simp [exec,finish,h]

theorem step_coupled {gap s t} (h : Coupled gap s t) (p : Program) (m : Bool) :
    Coupled gap (step p m s) (step p m t) := by
  by_cases funded : gap ≤ s.world.fuel
  · have eq := (if_pos funded).mp h
    have e : t.phase = s.phase := by rw [eq]; rfl
    unfold step
    rw [e]
    split <;> try exact h
    split
    · simp [Coupled,invalid,funded,eq,reduced]
    · exact block_coupled h _ _
  · have ht : t.phase = .refused := ((if_neg funded).mp h).1
    have fixed : step p m t = t := by simp [step,ht]
    rw [fixed]
    unfold step
    split <;> try exact h
    split
    · simpa only [Coupled,invalid,if_neg funded] using h
    · rename_i _ b _
      simpa only [block_stopped ht] using block_coupled h b m

theorem run_coupled {gap s t} (h : Coupled gap s t) (p : Program) (m : Bool) (n : Nat) :
    Coupled gap (run p m n s) (run p m n t) := by
  induction n generalizing s t with
  | zero => exact h
  | succ n ih => exact ih (step_coupled h p m)

theorem refusal {p : Program} {xs : Array UInt8} {cost clock b : Nat} (low : b < cost)
    (paid : (run p true clock (start xs cost)).world.fuel = 0) :
    let t := run p true clock (start xs b)
    t.phase = .refused ∧ t.world.fuel = 0 ∧ t.world.log = .refused ::
      strip (cost-b) (run p true clock (start xs cost)).world.log := by
  have init : Coupled (cost-b) (start xs cost) (start xs b) := by
    simp [Coupled,reduced,start,World.start,show cost-(cost-b) = b by omega]
  have h := run_coupled init p true clock
  unfold Coupled at h
  rw [paid,if_neg (by omega),Nat.sub_zero] at h
  exact h

end BufferCore
