import KeyValue.Provider

namespace KeyValue

/-- Size after an integral number of 64 KiB growth pages. -/
def capacity (haveBytes need : Nat) :=
  haveBytes + ((need - haveBytes + page - 1) / page) * page

theorem rounded (m n) :
    m ≤ capacity m n ∧ n ≤ capacity m n ∧
    (n ≤ m → capacity m n = m) ∧ (m < n → capacity m n < n + page) := by
  unfold capacity page
  omega

def pack (ptr len : Nat) : Int := ↑(ptr * word + len)

theorem unpack {ptr n} (a : ptr < 2147483648) (h : n ≤ valueCap) :
    0 ≤ pack ptr n ∧ pack ptr n < 9223372036854775808 ∧
    (pack ptr n).toNat / word = ptr ∧ (pack ptr n).toNat % word = n := by
  unfold pack word
  unfold valueCap FileWrite.bodyCap at h
  omega

structure Resource where
  budget : Nat := 16777216
  canGrow : Bool := true
  canBump : Bool := true
  canCopy : Bool := true
  deriving Repr, DecidableEq

inductive Stage where
  | size | reserve | set | copy | delivered
  deriving Repr, DecidableEq

structure Output where
  stage : Stage
  after : Input
  value : Int
  deriving Repr, DecidableEq

def grow (i : Input) (n : Nat) : Bytes :=
  i.memory ++ List.replicate (capacity i.memory.length n - i.memory.length) 0

def paste (m : Bytes) (ptr : Nat) (bs : Bytes) : Bytes :=
  m.take ptr ++ bs ++ m.drop (ptr + bs.length)

def Space (i : Input) (r : Resource) (n : Nat) :=
  n < word ∧ (n ≤ i.memory.length ∨
    (capacity i.memory.length n ≤ r.budget ∧ r.canGrow = true))

instance (i r n) : Decidable (Space i r n) := by unfold Space; infer_instance

def output (i : Input) (r : Resource) (bs : Bytes) : Output :=
  let stop := i.bump + bs.length
  if bs.length > valueCap then ⟨.size,i,-413⟩
  else if ¬ Space i r stop then ⟨.reserve,i,-500⟩
  else
    let mem := grow i stop
    if !r.canBump then ⟨.set,{i with memory := mem},-500⟩
    else if !r.canCopy then ⟨.copy,⟨mem,stop,i.exports⟩,-500⟩
    else ⟨.delivered,⟨paste mem i.bump bs,stop,i.exports⟩,pack i.bump bs.length⟩

def Enough (i : Input) (r : Resource) (bs : Bytes) :=
  bs.length ≤ valueCap ∧ Space i r (i.bump + bs.length) ∧
  r.canBump = true ∧ r.canCopy = true

theorem grown (i n) : (grow i n).length = capacity i.memory.length n := by
  have := (rounded i.memory.length n).1
  simp only [grow,List.length_append,List.length_replicate]
  omega

theorem output_ok {i r bs} : (output i r bs).stage = .delivered ↔ Enough i r bs := by
  dsimp only [output,Enough]
  (repeat' split) <;> simp_all <;> omega

theorem delivered {i r bs} (h : Enough i r bs) :
    output i r bs = ⟨.delivered,
      ⟨paste (grow i (i.bump + bs.length)) i.bump bs, i.bump + bs.length,i.exports⟩,
      pack i.bump bs.length⟩ := by
  rcases h with ⟨n,space,hb,hc⟩
  simp [output,Nat.not_lt.mpr n,space,hb,hc]

theorem placement {i r bs} (h : Enough i r bs) (ptr : i.bump ≤ i.memory.length) :
    let mem := (output i r bs).after.memory
    mem.take i.bump = i.memory.take i.bump ∧
    (mem.drop i.bump).take bs.length = bs ∧
    mem.drop (i.bump + bs.length) = (grow i (i.bump + bs.length)).drop (i.bump + bs.length) ∧
    mem.length = capacity i.memory.length (i.bump + bs.length) := by
  have g := grown i (i.bump + bs.length)
  have b := (rounded i.memory.length (i.bump + bs.length)).2.1
  have len : ((grow i (i.bump + bs.length)).take i.bump).length = i.bump := by
    rw [List.length_take]; omega
  rw [delivered h]
  dsimp only [paste]
  rw [List.append_assoc,List.take_left' len,List.drop_left' len,List.take_left]
  refine ⟨List.take_append_of_le_length ptr,rfl,?_,?_⟩
  · rw [← List.drop_drop,List.drop_left' len,List.drop_left]
  · rw [List.length_append,len,List.length_append,List.length_drop]
    omega

end KeyValue
