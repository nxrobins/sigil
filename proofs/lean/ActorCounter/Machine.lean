import ActorCounter.Image

namespace ActorCounter

def base : Nat := 65536

/-- The only represented guest cell is the little-endian i64 at the
    address passed by the host. Reject any other memory access. -/
structure VM where
  reg : Nat → Nat
  stack : List Nat
  count : Nat
  fuel : Nat

def boot (x y count fuel : Nat) : VM :=
  ⟨fun i => match i with | 0 => base | 1 => x | 2 => y | _ => 0, [], count, fuel⟩

def bit (b : Bool) : Nat := if b then 1 else 0

def VM.push (m : VM) (v : Nat) : VM := {m with stack := v :: m.stack}

def step (m : VM) (op : Op) : Option VM :=
  match op, m.stack with
  | .get i, _ => some (m.push (m.reg i))
  | .set i, v :: rest =>
      some {m with stack := rest, reg := fun k => if k = i then v else m.reg k}
  | .const32, _ => some (m.push 1)
  | .const64 v, _ => some (m.push v)
  | .load, p :: rest =>
      if p = base then some {m with stack := m.count :: rest} else none
  | .store, v :: p :: rest =>
      if p = base then some {m with count := v, stack := rest} else none
  | .ne, b :: a :: rest => some {m with stack := bit (a != b) :: rest}
  | .gtS, 0 :: a :: rest => some {m with stack := bit (signedSteps a > 0) :: rest}
  | .eqz, v :: rest => some {m with stack := bit (v == 0) :: rest}
  | .add, b :: a :: rest => some {m with stack := (a + b) % modulus :: rest}
  | .sub, b :: a :: rest => some {m with stack := (if a < b then modulus - (b - a) else a - b) :: rest}
  | .debit, 1 :: rest =>
      if m.fuel = 0 then none else some {m with stack := rest, fuel := m.fuel - 1}
  | _, _ => none

def block (m : VM) (code : List Op) : Option VM := code.foldlM step m

def pop (m : VM) : VM := {m with stack := m.stack.tail}

def branch (m : VM) : Bool := m.stack.headD 0 != 0

def ready (m : VM) (c n b : Nat) :=
  m.reg 0 = base ∧ m.stack = [] ∧ m.count = c ∧ signedSteps (m.reg 7) = n ∧ m.fuel = b

theorem compare (x y c b) :
    ∃ m, block (boot x y c b) compareCode = some m ∧
      m.stack = [bit (c != x)] ∧ branch m = (c != x) ∧
      m.count = c ∧ m.fuel = b ∧
      (∃ f, block (pop m) failCode = some f ∧ branch f = true ∧ f.count = c ∧ f.fuel = b) ∧
      (∃ t, block (pop m) enterCode = some t ∧ ready t c (signedSteps y) b) := by
  refine ⟨_,rfl,rfl,?_,rfl,rfl,⟨_,rfl,rfl,rfl,rfl⟩,⟨_,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  change (bit (c != x) != 0) = (c != x)
  cases (c != x) <;> rfl

theorem exhausted {m c n} (h : ready m c n 0) : block m guardCode = none := by
  rcases m with ⟨r,s,v,f⟩
  obtain ⟨_,rfl,_,_,rfl⟩ := h
  rfl

theorem guard_step {m c n b} (h : ready m c n (b+1)) :
    ∃ u, block m guardCode = some u ∧ branch u = decide (n = 0) ∧
      ready (pop u) c n b ∧ (pop u).reg 7 = m.reg 7 := by
  rcases m with ⟨r,s,v,f⟩
  obtain ⟨addr,rfl,rfl,rfl,rfl⟩ := h
  refine ⟨_,rfl,?_,⟨addr,rfl,rfl,rfl,rfl⟩,rfl⟩
  change (bit (bit (signedSteps (r 7) > 0) == 0) != 0) = _
  cases signedSteps (r 7) <;> rfl

def storeCode := updateCode.take 12
def leftCode := updateCode.drop 12

theorem store_step {m c n b} (h : ready m c n b) :
    ∃ u, block m storeCode = some u ∧ ready u ((c+1)%modulus) n b := by
  rcases m with ⟨r,s,v,f⟩
  obtain ⟨addr,rfl,rfl,left,rfl⟩ := h
  change r 0 = base at addr
  have rep : r = fun i => if i = 0 then base else r i := by
    funext i; split <;> simp_all
  rw [rep]
  exact ⟨_,rfl,rfl,rfl,rfl,left,rfl⟩

theorem subtract_step {m c n b} (h : ready m c (n+1) b) :
    ∃ v, block m leftCode = some v ∧ ready v c n b := by
  rcases m with ⟨r,s,v,f⟩
  obtain ⟨addr,rfl,rfl,lt,rfl⟩ := h
  change r 0 = base at addr
  change signedSteps (r 7) = n + 1 at lt
  have eq : signedSteps (if r 7 < 1 then modulus - (1 - r 7) else r 7 - 1) = n := by
    unfold signedSteps at *
    split at lt <;> try omega
    rw [if_neg (show ¬r 7 < 1 by omega), if_pos (by omega)]
    omega
  exact ⟨_,rfl,addr,rfl,rfl,eq,rfl⟩

theorem memory_step {m c n b} (h : ready m c (n+1) b) :
    ∃ v, block m updateCode = some v ∧ ready v ((c+1)%modulus) n b := by
  obtain ⟨u,first,mid⟩ := store_step h
  obtain ⟨v,last,ok⟩ := subtract_step mid
  refine ⟨v,?_,ok⟩
  rw [show updateCode = storeCode ++ leftCode from rfl,block,List.foldlM_append]
  unfold block at first last
  rw [first]; change List.foldlM step u leftCode = some v; exact last

theorem returning {m c n b} (h : ready m c n b) :
    ∃ v, block m returnCode = some v ∧ v.stack = [c] ∧ v.count = c ∧ v.fuel = b := by
  rcases m with ⟨r,s,v,f⟩
  obtain ⟨addr,rfl,rfl,_,rfl⟩ := h
  change r 0 = base at addr
  have rep : r = fun i => if i = 0 then base else r i := by
    funext i; split <;> simp_all
  rw [rep]
  exact ⟨_,rfl,rfl,rfl,rfl⟩

end ActorCounter
