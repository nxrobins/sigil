import KeyValue.Operations

namespace KeyValue

variable {i : Input} {v : Service} {c : Cell} {bs : Bytes} {a : List Act}

theorem receive_after (i r bs) :
    applyInput i (receive i bs (output i r bs).stage) = (output i r bs).after := by
  dsimp only [output]
  (repeat' split) <;> rfl

theorem success_code {r} :
    0 ≤ (output i r bs).value ↔ (output i r bs).stage = .delivered := by
  dsimp only [output]
  (repeat' split) <;> simp [pack] <;> omega

theorem read_ok : 0 ≤ (read i v c).code ↔
    ∃ bs, c.published = some bs ∧ v.readFailure = none ∧ Enough i v.resource bs := by
  cases h : c.published with
  | none => simp [read,h]
  | some data =>
    cases e : v.readFailure <;> simp [read,h,e,success_code,output_ok]

theorem read_effect (h : c.published = some bs) (served : v.readFailure = none) :
    let out := output i v.resource bs
    (read i v c).events = .requestRead :: .readEnd bs true :: receive i bs out.stage ∧
    (read i v c).code = out.value ∧ applyInput i (read i v c).events = out.after := by
  simp only [read,h,served]
  exact ⟨trivial,trivial,receive_after ..⟩

theorem read_success (h : c.published = some bs) (served : v.readFailure = none)
    (ok : Enough i v.resource bs) (ptr : i.bump ≤ i.memory.length)
    (low : i.bump < 2147483648) :
    let out := applyInput i (read i v c).events
    let n := (read i v c).code
    0 ≤ n ∧ n < 9223372036854775808 ∧ n.toNat / word = i.bump ∧
    n.toNat % word = bs.length ∧ out.bump = i.bump + bs.length ∧
    out.memory.take i.bump = i.memory.take i.bump ∧
    (out.memory.drop i.bump).take bs.length = bs ∧
    out.memory.drop (i.bump + bs.length) = (grow i (i.bump + bs.length)).drop (i.bump + bs.length) ∧
    out.memory.length = capacity i.memory.length (i.bump + bs.length) := by
  obtain ⟨_,code,after⟩ := read_effect (i:=i) h served
  obtain ⟨lo,hi,p,n⟩ := unpack low ok.1
  dsimp only
  rw [code,after]
  have mem := placement ok ptr
  rw [delivered ok] at mem ⊢
  exact ⟨lo,hi,p,n,rfl,mem⟩

theorem oversize (h : c.published = some bs) (served : v.readFailure = none)
    (too : valueCap < bs.length) (i) :
    read i v c = ⟨[.requestRead,.readEnd bs true],-413⟩ := by
  simp only [read,h,served,output,if_pos too]; rfl

theorem interrupted {n} (h : c.published = some bs) (bad : v.readFailure = some n) (i) :
    read i v c = ⟨[.requestRead,.readEnd (bs.take n) false],-404⟩ ∧
      bs.take n <+: bs := by
  simp only [read,h,bad]
  exact ⟨trivial,List.take_prefix ..⟩

theorem read_cut (p : a <+: (read i v c).events) :
    applyCell c a = c := by
  have all : ∀ e ∈ (read i v c).events, update c e = c := by
    unfold read
    split
    · simp [update]
    · split
      · simp [update]
      · dsimp only
        unfold receive
        split <;> simp [update]
  have each : ∀ e ∈ a, update c e = c := fun e he => all e (p.mem he)
  clear p
  induction a with
  | nil => rfl
  | cons e es ih =>
    change applyCell (update c e) es = c
    rw [each e (by simp)]
    exact ih (fun x hx => each x (by simp [hx]))

theorem delete_cut (v c i) (p : a <+: (delete v c).events) :
    applyInput i a = i ∧ (applyCell c a = c ∨
      (applyCell c a = ⟨none,c.temporary⟩ ∧ (delete v c).code = 0)) := by
  unfold delete at p ⊢
  (repeat' split at p) <;> simp_all [List.prefix_cons_iff]
  all_goals first | (rcases p with rfl | ⟨t,rfl,rfl | rfl⟩) | (rcases p with rfl | rfl)
  all_goals first | exact ⟨rfl,rfl⟩ | exact ⟨rfl,.inl rfl⟩ | exact ⟨rfl,.inr rfl⟩

end KeyValue
