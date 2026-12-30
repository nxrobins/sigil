import ActorCounter.Iteration

namespace ActorTransfer
open ActorCounter

def childBase : Nat := 2 * base

/-- Rebase only local zero, the hidden state address. Never rewrite data
    that happens to have the same value as a pointer. -/
def move (m : VM) : VM :=
  {m with reg := fun i => if i = 0 then childBase else m.reg i}

def physical (m : VM) (op : Op) : Option VM :=
  match op, m.stack with
  | .load, p :: rest =>
      if p = childBase then some {m with stack := m.count :: rest} else none
  | .store, v :: p :: rest =>
      if p = childBase then some {m with count := v, stack := rest} else none
  | _, _ => step m op

def eval (m : VM) (code : List Op) := code.foldlM physical m

theorem outside (m : VM) (p v : Nat) (separate : p < childBase) :
    physical {m with stack := [p]} .load = none ∧
    physical {m with stack := [v,p]} .store = none := by
  simp [physical,Nat.ne_of_lt separate]

theorem checkedStore {m c n b} (ok : ready m c n b) :
    ∃ v, eval (move m) storeCode = some v ∧ v.count = advance c 1 ∧ v.fuel = b := by
  rcases m with ⟨r,s,v,f⟩
  obtain ⟨_,rfl,rfl,_,rfl⟩ := ok
  exact ⟨_,rfl,rfl,rfl⟩

theorem translated {m c n b} (ok : ready m c n b) :
    ∃ v, eval (move m) updateCode = some v ∧
      v.count = (c+1) % modulus ∧ v.fuel = b ∧ v.reg 0 = childBase ∧
      v.reg 7 = (if m.reg 7 < 1 then modulus - (1 - m.reg 7) else m.reg 7 - 1) ∧
      v.stack = [] := by
  rcases m with ⟨r,s,v,f⟩
  obtain ⟨_,rfl,rfl,_,rfl⟩ := ok
  exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Reuse the non-memory operations verbatim. At a loop boundary
    the next iteration observes only slots zero and seven. -/
def atGuard (m : VM) (c n b : Nat) :=
  m.reg 0 = childBase ∧ m.stack = [] ∧ m.count = c ∧ signedSteps (m.reg 7) = n ∧ m.fuel = b

theorem resetFrame {m c n b} (ok : atGuard m c n b) : atGuard (frame m) c n b := by
  unfold atGuard
  rw [frame_slot m 0 (by decide),frame_slot m 7 (by decide)]
  exact ok

theorem update {m c n b} (ok : atGuard m c (n+1) b) :
    ∃ v, eval m updateCode = some v ∧ atGuard v (advance c 1) n b := by
  let p := {m with reg := fun i => if i = 0 then base else m.reg i}
  have eq : move p = m := by
    have z := ok.1
    have f : (fun i => if i = 0 then childBase else p.reg i) = m.reg := by
      funext i
      by_cases h : i = 0 <;> simp [h,z,p]
    simp only [move,f,p]
  have r : ready p c (n+1) b := ⟨rfl,ok.2⟩
  obtain ⟨v,h,word,fuel,ptr,left,stk⟩ := translated r
  rw [eq] at h
  refine ⟨v,h,ptr,stk,word,?_,fuel⟩
  rw [left]
  have lt := r.2.2.2.1
  unfold signedSteps at *
  split at lt <;> try omega
  rw [if_neg (show ¬p.reg 7 < 1 by omega), if_pos (by omega)]
  omega

def cycle : Nat → VM → Option Reply
  | 0, m => if (eval m guardCode).isNone then some ⟨m.count,m.fuel,.exhausted⟩ else none
  | b+1, m => do
    let u ← eval m guardCode
    if branch u then
      let v ← eval (pop u) returnCode
      let w ← v.stack.head?
      return ⟨v.count,v.fuel,.value w⟩
    else
      let v ← eval (pop u) updateCode
      cycle b (frame v)

theorem atTest {m c n b} (h : atGuard m c n (b+1)) :
    ∃ u, eval m guardCode = some u ∧ branch u = decide (n = 0) ∧
      atGuard (pop u) c n b := by
  rcases m with ⟨r,s,v,f⟩
  obtain ⟨addr,rfl,rfl,rfl,rfl⟩ := h
  refine ⟨_,rfl,?_,⟨addr,rfl,rfl,rfl,rfl⟩⟩
  change (bit (bit (signedSteps (r 7) > 0) == 0) != 0) = _
  cases signedSteps (r 7) <;> rfl

theorem atReturn {m c n b} (h : atGuard m c n b) :
    ∃ v, eval m returnCode = some v ∧ v.stack = [c] ∧ v.count = c ∧ v.fuel = b := by
  rcases m with ⟨r,s,v,f⟩
  obtain ⟨addr,rfl,rfl,_,rfl⟩ := h
  have rep : r = fun i => if i = 0 then childBase else r i := by
    funext i; split <;> simp_all
  rw [rep]
  exact ⟨_,rfl,rfl,rfl,rfl⟩

theorem completes {m c n b} (h : atGuard m c n b) (bound : c < modulus) :
    cycle b m = some (finish c n b) := by
  induction b generalizing m c n with
  | zero =>
    have empty : eval m guardCode = none := by
      rcases m with ⟨r,s,v,f⟩
      obtain ⟨_,rfl,_,_,rfl⟩ := h
      rfl
    simp [cycle,empty,finish,advance,h.2.2.1,h.2.2.2.2,Nat.mod_eq_of_lt bound]
  | succ b ih =>
    obtain ⟨u,test,jump,next⟩ := atTest h
    cases n with
    | zero =>
      obtain ⟨v,ret,stack,val,paid⟩ := atReturn next
      simp [cycle,test,jump,ret,stack,val,paid,finish,advance,Nat.mod_eq_of_lt bound]
    | succ n =>
      obtain ⟨v,write,good⟩ := update next
      have cont := ih (resetFrame good) (bounded c 1)
      rw [← finish_next]
      simp [cycle,test,jump,write,cont,advance]

def tick (x y c b : Nat) : Option Reply := do
  let m ← eval (move (boot x y c b)) compareCode
  if branch m then
    let u ← eval (pop m) failCode
    guard (branch u)
    return ⟨u.count,u.fuel,.stale⟩
  else
    let u ← eval (pop m) enterCode
    cycle b u

theorem tick_exact (x y c b : Nat) (bound : c < modulus) :
    tick x y c b = some (contract x y c b) := by
  have start : ∃ m, eval (move (boot x y c b)) compareCode = some m ∧
      branch m = (c != x) ∧
      (∃ f, eval (pop m) failCode = some f ∧ branch f = true ∧ f.count = c ∧ f.fuel = b) ∧
      (∃ t, eval (pop m) enterCode = some t ∧ atGuard t c (signedSteps y) b) := by
    refine ⟨_,rfl,?_,⟨_,rfl,rfl,rfl,rfl⟩,⟨_,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
    change (bit (c != x) != 0) = (c != x)
    cases (c != x) <;> rfl
  obtain ⟨m,first,test,⟨f,fail,stop,v,paid⟩,⟨t,beginLoop,ok⟩⟩ := start
  have run := completes ok bound
  by_cases eq : c = x
  · subst x; simp [tick,first,test,beginLoop,run,contract]
  · simp [tick,first,test,eq,fail,stop,v,paid,contract,guard]

end ActorTransfer
