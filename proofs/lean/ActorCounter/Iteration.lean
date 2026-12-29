import ActorCounter.Loop

namespace ActorCounter

/-- One taken back edge. Neither the host nor another handler intervenes. -/
def again (m : VM) : Option VM := do
  let u ← block m guardCode
  guard (!branch u)
  let v ← block (pop u) updateCode
  return frame v

def iterations : Nat → VM → Option VM
  | 0, m => some m
  | i+1, m => (again m).bind (iterations i)

theorem no_back_edge {m c b n} (h : ready m c n b) (last : n = 0 ∨ b = 0) :
    again m = none := by
  cases b with
  | zero => simp [again,exhausted h]
  | succ b =>
    obtain ⟨u,test,jump,_,_⟩ := guard_step h
    have z : n = 0 := by omega
    simp [again,test,jump,z,guard,failure]

theorem take_edge {m c b n} (h : ready m c (n+1) (b+1)) :
    ∃ v, again m = some v ∧ ready v (advance c 1) n b := by
  obtain ⟨u,test,jump,good,_⟩ := guard_step h
  obtain ⟨v,store,next⟩ := memory_step good
  exact ⟨frame v,by simp [again,test,jump,store,guard],frame_ready next⟩

theorem prefix_exact {m c b n} (h : ready m c n b) (bound : c < modulus) (i) :
    (i ≤ min n b ↔ ∃ v, iterations i m = some v) ∧
    ∀ v, iterations i m = some v → ready v (advance c i) (n-i) (b-i) := by
  induction i generalizing m c b n with
  | zero => simp [iterations,advance,Nat.mod_eq_of_lt bound,h]
  | succ i ih =>
    by_cases last : n = 0 ∨ b = 0
    · have z : min n b = 0 := by omega
      simp [iterations,no_back_edge h last,z]
    obtain ⟨n',rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨b',rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
    obtain ⟨u,jump,next⟩ := take_edge h
    have cut := ih next (bounded c 1)
    have reduce : iterations (i+1) m = iterations i u := by rw [iterations,jump]; rfl
    rw [reduce]
    constructor
    · rw [← cut.1]; omega
    · intro v ok
      have state := cut.2 v ok
      rw [compose, Nat.add_comm 1] at state
      simpa using state

theorem charge_bound (x y c b) (valid : c < modulus) :
    (contract x y c b).count < modulus ∧ (contract x y c b).fuel ≤ b ∧
    b - (contract x y c b).fuel = if c = x then min (signedSteps y+1) b else 0 := by
  by_cases eq : c = x
  · simp only [contract,eq,if_true,finish]
    exact ⟨bounded _ _,by omega,by omega⟩
  simp [contract,eq,valid]

end ActorCounter
