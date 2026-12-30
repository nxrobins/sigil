import Codec.Machine

namespace Codec.Air

theorem paid (call : Target) (s : State) : perform call false s .pay = charge s := by
  rcases s with ⟨p,r,w⟩
  cases p <;> rfl

theorem inject_one (call : Target) (s : State) (o : Op) :
    (inject o).foldl (perform call false) s = perform call true s o := by
  cases o <;> try rfl
  rw [inject,List.foldl_cons,paid]
  rfl

theorem operations (call : Target) (s : State) (ops : List Op) :
    (ops.flatMap inject).foldl (perform call false) s = ops.foldl (perform call true) s := by
  induction ops generalizing s with
  | nil => rfl
  | cons o ops ih =>
    rw [List.flatMap_cons,List.foldl_append,inject_one,ih,List.foldl_cons]

theorem same_block (call : Target) (s : State) (b : Block) :
    block call false s b.meter = block call true s b := by
  rcases b with ⟨ops,e⟩
  cases e <;> simp only [block,Block.meter,List.foldl_append,operations,List.foldl_cons,
    List.foldl_nil,paid]

theorem same_step (call : Target) (s : State) (p : Fn) :
    step call false p.meter s = step call true p s := by
  unfold step
  cases s.phase <;> try rfl
  rename_i k
  simp only [Fn.meter,List.getElem?_map]
  cases p.blocks[k]? with
  | none => rfl
  | some b => exact same_block call s b

theorem same_run (call : Target) (s : State) (p : Fn) (n : Nat) :
    run call false p.meter n s = run call true p n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [run,run,same_step,ih]

-- Every prefix ends at an original instruction boundary or immediately
-- after the added debit that precedes a call or a loop exit test.
def Before (call : Target) (s : State) (ops : List Op) (u : State) :=
  (∃ pre post, ops = pre ++ post ∧ u = pre.foldl (perform call true) s) ∨
  ∃ pre post x f y, ops = pre ++ .call x f y :: post ∧
    u = charge (pre.foldl (perform call true) s)

theorem extra (call : Target) (s : State) (o : Op) {u ops}
    (h : Before call (perform call true s o) ops u) : Before call s (o::ops) u := by
  rcases h with ⟨pre,post,rfl,rfl⟩|⟨pre,post,x,f,y,rfl,rfl⟩
  · exact .inl ⟨o::pre,post,rfl,rfl⟩
  exact .inr ⟨o::pre,post,x,f,y,rfl,rfl⟩

theorem inserted (call : Target) (s : State) (ops : List Op) (n : Nat) :
    Before call s ops (((ops.flatMap inject).take n).foldl (perform call false) s) := by
  induction ops generalizing s n with
  | nil => exact .inl ⟨[],[],rfl,by simp⟩
  | cons o ops ih =>
    cases n with
    | zero => exact .inl ⟨[],o::ops,rfl,rfl⟩
    | succ n =>
      cases o <;> try exact extra call s _ (ih _ n)
      rename_i x f y
      cases n with
      | zero =>
        simp only [List.flatMap_cons,inject,List.cons_append,List.nil_append,
          List.take_succ_cons,List.take_zero,List.foldl_cons,List.foldl_nil,paid]
        exact .inr ⟨[],ops,x,f,y,rfl,rfl⟩
      | succ n =>
        simp only [List.flatMap_cons,inject,List.cons_append,List.nil_append,
          List.take_succ_cons,List.foldl_cons,paid]
        exact extra call s (.call x f y) (ih _ n)

def Explained (call : Target) (s : State) (b : Block) (u : State) :=
  Before call s b.ops u ∨
  ∃ x y z, b.exit = .loop x y z ∧ u = charge (b.ops.foldl (perform call true) s)

theorem prefix_block (call : Target) (s : State) (b : Block) (i : Nat) :
    Explained call s b ((b.meter.ops.take i).foldl (perform call false) s) := by
  rcases b with ⟨ops,e⟩
  cases e <;> try exact .inl (inserted call s ops i)
  rename_i x y z
  rw [Block.meter]
  simp only [List.take_append]
  by_cases h : i ≤ (ops.flatMap inject).length
  · simp only [Nat.sub_eq_zero_of_le h,List.take_zero,List.append_nil]
    exact .inl (inserted call s ops i)
  · have lt := Nat.lt_of_not_ge h
    have le : [Op.pay].length ≤ i - (ops.flatMap inject).length := by
      simp only [List.length_cons,List.length_nil]; omega
    rw [List.take_of_length_le (Nat.le_of_lt lt),List.take_of_length_le le,List.foldl_append,
      operations,List.foldl_cons,List.foldl_nil,paid]
    exact .inr ⟨x,y,z,rfl,rfl⟩

theorem substitution (t : Tool) (s : State) (k : Nat) :
    run (real t) false (entry t).meter k s = run (spec t) true (entry t) k s := by
  rw [agree,same_run]

theorem cuts (t : Tool) (s : State) (k i : Nat) (b : Block) :
    let a := run (spec t) true (entry t) k s
    let m := run (real t) false (entry t).meter k s
    Explained (spec t) a b ((b.meter.ops.take i).foldl (perform (real t) false) m) := by
  dsimp only
  rw [substitution,agree]
  exact prefix_block ..

end Codec.Air
