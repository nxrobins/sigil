import ExpressionWasm.Control

namespace ExpressionWasm
open Expressions.Air
open BufferCore (State World Heap Event Regs Phase put finish Legal Protected Exit word base
  invalid assign Bin Sections Ty Word Failed start)
open BufferWasm (Val Locals Stack Store Result memory locals initialLocals install kind value
  initial_locals initial_store local_read bit)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

open BufferWasm (Progress exit_small)

theorem resume_store (p v) : (resume p v).store = v.store := by cases v <;> rfl

theorem branch_progress (d ls r w) : Progress w (branch d ls r w).store := by
  unfold branch
  split <;> exact .inl rfl

theorem action_progress (i p r s w) : Progress w (action i p r s w).store := by
  unfold action
  split
  · split <;> first | exact .inl rfl | exact branch_progress ..
  · split <;> repeat' first | exact .inl rfl | exact branch_progress .. | split
  · rw [resume_store]; exact BufferWasm.action_progress ..
  · repeat' first | exact .inl rfl | split
  · exact .inl rfl

theorem progress (v : VM) : Progress v.store (step v).store := by
  cases v with
  | halt => exact .inl rfl
  | live pc r s w =>
    rcases pc with ⟨c,ls⟩
    simp only [step]
    split <;> first | exact .inl rfl | exact action_progress ..

theorem monotone (n : Nat) (v : VM) : Progress v.store (walk n v).store := by
  induction n generalizing v with
  | zero => exact .inl rfl
  | succ n ih =>
    rw [walk]
    rcases progress v with eq|lt
    · rw [eq]; exact ih _
    rcases ih (step v) with eq|lt2
    · rw [←eq]; exact .inr lt
    obtain ⟨l,a,ea⟩ := lt
    obtain ⟨r,b,eb⟩ := lt2
    exact .inr ⟨Nat.lt_trans l r,b++a,by rw [List.append_assoc,ea,eb]⟩

theorem between {m : Nat} {v u : VM} (eq : walk m v = u)
    (small : u.store.log.length ≤ v.store.log.length+1) {i : Nat} (le : i ≤ m) :
    (walk i v).store = v.store ∨ (walk i v).store = u.store := by
  have tail := monotone (m-i) (walk i v)
  rw [←compose,Nat.add_sub_of_le le,eq] at tail
  rcases monotone i v with e|lt
  · exact .inl e.symm
  rcases tail with e|lt'
  · exact .inr e
  exact False.elim ((Nat.not_lt_of_ge small) (Nat.lt_of_le_of_lt lt.1 lt'.1))

theorem op_small (s : State) (o : Op) :
    (exec s o).world.log.length ≤ s.world.log.length+1 := by
  cases o with
  | base => exact BufferWasm.op_small ..
  | extra =>
    simp only [exec]
    repeat' first | exact Nat.le_succ _ | split

def Span (P : Store → Prop) (m : Nat) (v u : VM) : Prop :=
  walk m v = u ∧ ∀ i, i ≤ m → P (walk i v).store

theorem Span.join {P m n u v w} (a : Span P m u v) (b : Span P n v w) :
    Span P (m+n) u w := by
  refine ⟨by rw [compose,a.1,b.1],fun i le => ?_⟩
  by_cases h : i ≤ m
  · exact a.2 i h
  rw [←Nat.add_sub_of_le (show m ≤ i by omega),compose,a.1]
  exact b.2 _ (by omega)

theorem single {P : Store → Prop} {m v u} (eq : walk m v = u)
    (small : u.store.log.length ≤ v.store.log.length+1) (a : P v.store) (b : P u.store) :
    Span P m v u := by
  refine ⟨eq, fun i le => ?_⟩
  rcases between eq small le with e|e
  · rw [e]; exact a
  · rw [e]; exact b


end ExpressionWasm
