import CodecWasm.Graph

namespace CodecWasm
open Codec (Tool)
open Codec.Air

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

-- A non-silent step grows the event log. This also accounts for
-- administrative steps and for absorbing failure states.
def Progress (w v : Store) : Prop := w = v ∨ (w.log.length < v.log.length ∧ ∃ added, added ++ w.log = v.log)

theorem branch_progress (d ls r w) : Progress w (branch d ls r w).store := by
  unfold branch
  split <;> exact .inl rfl

set_option maxHeartbeats 1000000 in
theorem action_progress (f i p r s w) : Progress w (action f i p r s w).store := by
  unfold action
  split <;> (repeat' first | exact .inl rfl | exact branch_progress .. | split)
  all_goals exact .inr ⟨Nat.lt_succ_self _,[_],rfl⟩

theorem progress (f : Body) (v : VM) : Progress v.store (step f v).store := by
  cases v with
  | halt => exact .inl rfl
  | called a frame pc r s w =>
    simp only [step]
    split <;> first | exact .inl rfl | exact .inr ⟨Nat.lt_succ_self _,[_],rfl⟩
  | live pc r s w =>
    rcases pc with ⟨c,ls⟩
    simp only [step]
    split <;> first | exact .inl rfl | exact action_progress ..

theorem monotone (f : Body) (n : Nat) (v : VM) : Progress v.store (walk f n v).store := by
  induction n generalizing v with
  | zero => exact .inl rfl
  | succ n ih =>
    rw [walk]
    rcases progress f v with eq|lt
    · rw [eq]; exact ih _
    rcases ih (step f v) with eq|lt2
    · rw [←eq]; exact .inr lt
    obtain ⟨l,a,ea⟩ := lt
    obtain ⟨r,b,eb⟩ := lt2
    exact .inr ⟨Nat.lt_trans l r,b++a,by rw [List.append_assoc,ea,eb]⟩

theorem between {f : Body} {m : Nat} {v u : VM} (eq : walk f m v = u)
    (small : u.store.log.length ≤ v.store.log.length+1) {i : Nat} (le : i ≤ m) :
    (walk f i v).store = v.store ∨ (walk f i v).store = u.store := by
  have tail := monotone f (m-i) (walk f i v)
  rw [←compose,Nat.add_sub_of_le le,eq] at tail
  rcases monotone f i v with e|lt
  · exact .inl e.symm
  rcases tail with e|lt'
  · exact .inr e
  exact False.elim ((Nat.not_lt_of_ge small) (Nat.lt_of_le_of_lt lt.1 lt'.1))

theorem op_small (t : Codec.Tool) (s : State) (o : Op) :
    (exec t s o).world.log.length ≤ s.world.log.length+1 := by
  rcases s with ⟨p,r,w⟩
  cases p <;> try exact Nat.le_succ _
  cases o <;> simp only [exec,perform,act,charge]
  all_goals repeat' first | exact Nat.le_succ _ | exact Nat.le_refl _ | split

theorem exit_small (s : State) (e : Exit) :
    (finish s e).world.log.length ≤ s.world.log.length+1 := by
  unfold finish
  simp only [fault]
  repeat' first | exact Nat.le_succ _ | exact Nat.le_refl _ | split

def Span (f : Body) (P : Store → Prop) (m : Nat) (v u : VM) : Prop :=
  walk f m v = u ∧ ∀ i, i ≤ m → P (walk f i v).store

theorem Span.join {f P m n u v w} (a : Span f P m u v) (b : Span f P n v w) :
    Span f P (m+n) u w := by
  refine ⟨by rw [compose,a.1,b.1],fun i le => ?_⟩
  by_cases h : i ≤ m
  · exact a.2 i h
  rw [←Nat.add_sub_of_le (show m ≤ i by omega),compose,a.1]
  exact b.2 _ (by omega)

theorem single {f : Body} {P : Store → Prop} {m v u} (eq : walk f m v = u)
    (small : u.store.log.length ≤ v.store.log.length+1) (a : P v.store) (b : P u.store) :
    Span f P m v u := by
  refine ⟨eq, fun i le => ?_⟩
  rcases between eq small le with e|e
  · rw [e]; exact a
  · rw [e]; exact b

end CodecWasm
