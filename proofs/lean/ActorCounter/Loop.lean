import ActorCounter.Machine

namespace ActorCounter

inductive Result where
  | value (word : Nat)
  | stale
  | exhausted
  deriving DecidableEq, Repr

structure Reply where
  count : Nat
  fuel : Nat
  result : Result
  deriving DecidableEq, Repr

/-- Materialize exactly the three parameters and twelve local slots at
    the back edge. No register closure chain grows with the loop. -/
def frame (m : VM) : VM :=
  let slots := Array.ofFn (fun i : Fin 15 => m.reg i.val)
  {m with reg := fun i => slots[i]?.getD 0}

theorem frame_slot (m : VM) (i) (h : i < 15) : (frame m).reg i = m.reg i := by
  simp [frame,h]

theorem frame_ready {m c n b} (h : ready m c n b) : ready (frame m) c n b := by
  unfold ready
  rw [frame_slot m 0 (by decide),frame_slot m 7 (by decide)]
  exact h

/-- Control over the fixed blocks in Image. The index bounds successful
    guard calls. A zero balance still attempts the next guard. -/
def loop : Nat → VM → Option Reply
  | 0, m => if (block m guardCode).isNone then some ⟨m.count,m.fuel,.exhausted⟩ else none
  | b+1, m => do
    let u ← block m guardCode
    if branch u then
      let v ← block (pop u) returnCode
      let w ← v.stack.head?
      return ⟨v.count,v.fuel,.value w⟩
    else
      let v ← block (pop u) updateCode
      loop b (frame v)

def execute (x y c b : Nat) : Option Reply := do
  let m ← block (boot x y c b) compareCode
  if branch m then
    let u ← block (pop m) failCode
    guard (branch u)
    return ⟨u.count,u.fuel,.stale⟩
  else
    let u ← block (pop m) enterCode
    loop b u

def advance (c ticks : Nat) := (c + ticks) % modulus

def finish (c n b : Nat) : Reply :=
  let v := advance c (min n b)
  ⟨v,b-(n+1),if n < b then .value v else .exhausted⟩

def contract (x y c b : Nat) : Reply :=
  if c = x then finish c (signedSteps y) b else ⟨c,b,.stale⟩

theorem bounded (c k) : advance c k < modulus := Nat.mod_lt _ (by decide)

theorem compose (c i j) : advance (advance c i) j = advance c (i+j) := by
  unfold advance
  rw [Nat.mod_add_mod,Nat.add_assoc]

theorem finish_next (c n b) :
    finish (advance c 1) n b = finish c (n+1) (b+1) := by
  simp only [finish,compose,Nat.succ_lt_succ_iff]
  rw [show 1 + min n b = min (n+1) (b+1) by omega,
    show b - (n+1) = b+1-(n+1+1) by omega]

theorem loop_exact {m c n b} (h : ready m c n b) (bound : c < modulus) :
    loop b m = some (finish c n b) := by
  induction b generalizing m c n with
  | zero =>
    rw [loop,exhausted h]
    simp [finish,advance,h.2.2.1,h.2.2.2.2,Nat.mod_eq_of_lt bound]
  | succ b ih =>
    obtain ⟨u,test,jump,next,_⟩ := guard_step h
    cases n with
    | zero =>
      obtain ⟨v,ret,stack,val,paid⟩ := returning next
      simp [loop,test,jump,ret,stack,val,paid,finish,advance,Nat.mod_eq_of_lt bound]
    | succ n =>
      obtain ⟨v,write,good⟩ := memory_step next
      have cont := ih (frame_ready good) (bounded c 1)
      rw [← finish_next]
      simp [loop,test,jump,write,cont,advance]

theorem execute_exact (x y c b) (bound : c < modulus) :
    execute x y c b = some (contract x y c b) := by
  obtain ⟨m,first,_,test,_,_,⟨f,fail,stop,v,paid⟩,⟨t,start,ok⟩⟩ := compare x y c b
  have run := loop_exact ok bound
  by_cases eq : c = x
  · subst x; simp [execute,first,test,start,run,contract]
  · simp [execute,first,test,eq,fail,stop,v,paid,contract,guard]

theorem exact_reply {x y c b w} :
    (contract x y c b).result = .value w ↔
      c = x ∧ signedSteps y < b ∧ w = advance c (signedSteps y) := by
  unfold contract finish
  by_cases eq : c = x
  · by_cases ok : signedSteps y < b
    · simp [eq,ok,Nat.min_eq_left (Nat.le_of_lt ok),eq_comm]
    · simp [eq,ok]
  simp [eq]

theorem last_guard (c y) :
    contract c y c (signedSteps y) = ⟨advance c (signedSteps y),0,.exhausted⟩ := by
  simp [contract,finish]

end ActorCounter
