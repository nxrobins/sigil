import ExpressionCompiler.Load

namespace ExpressionCompiler
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase start assign finish Legal Protected Exit word base)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem fromRight {P : Bytes → Prop} (a : Bytes) (nil : P [])
    (snoc : ∀ xs x, P xs → P (xs ++ [x])) : P a := by
  suffices ∀ b : Bytes, P b.reverse by simpa using this a.reverse
  intro b
  induction b with
  | nil => exact nil
  | cons x t ih => rw [List.reverse_cons]; exact snoc _ _ ih

-- Each successful backward load prepends one low byte. The equation
-- includes an arbitrary suffix already held in the accumulator.
theorem backward {xs r i d p} {w : World} {ys} {tail : Bytes} (k : Keys xs r i d p)
    (z : Buffer xs w.heap ys) (todo done : Bytes)
    (index : r 27 = some (word (i+todo.length)))
    (acc : r 26 = some (collect done)) (hi : i + todo.length ≤ xs.size)
    (suffix : (bytes xs).drop i = todo ++ done ++ tail)
    (pay : todo.length+1 ≤ w.fuel) :
    ∃ r' w', Path (live 9 r w) (live 11 r' w') ∧ Keys xs r' i d p ∧
      r' 26 = some (collect (todo++done)) ∧ w'.heap = w.heap ∧
      w'.fuel + (todo.length+1) = w.fuel := by
  have small : xs.size ≤ 4096 := z.small
  induction todo using fromRight generalizing done r w with
  | nil =>
    obtain ⟨u,e,l,a,j⟩ := load_test (w := w) k index (by omega) (by omega) (by omega)
    rw [acc] at a
    simp only [List.length_nil,Nat.add_zero,Nat.lt_irrefl,if_false] at e
    refine ⟨u,w.pay,.single e,l,a,rfl,?_⟩
    simp only [World.pay,List.length_nil] at pay ⊢
    omega
  | snoc t x ih =>
    obtain ⟨u,e,l,a,j⟩ := load_test (w := w) k index (by omega) (by omega) (by omega)
    rw [acc] at a
    have eq : (t ++ [x]).length = t.length + 1 := by simp
    rw [eq,←Nat.add_assoc] at j
    rw [eq] at pay hi
    rw [eq,if_pos (by omega)] at e
    have get : (bytes xs)[i+t.length]? = some x := by
      rw [←List.getElem?_drop,suffix,List.append_assoc,List.append_assoc,
        List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
      rfl
    obtain ⟨v,f,m,b,q⟩ := load_byte (w := w.pay) l
      (j := i+t.length) j
      a (by omega) (z.input _ _ get)
    let w₁ := w.pay.load (base+(i+t.length)) (UInt8.ofBitVec x)
    have fuel : w₁.fuel = w.fuel-1 := rfl
    have s : (bytes xs).drop i = t ++ (x::done) ++ tail := by
      rw [suffix];simp [List.append_assoc]
    obtain ⟨r',w',path,key,val,heap,spent⟩ := ih (w := w₁) m z (x::done) q b (by omega) s (by omega)
    refine ⟨r',w',(Path.single e).trans ((Path.single f).trans path),key,?_,heap,?_⟩
    · simpa [List.append_assoc] using val
    rw [eq];omega

end ExpressionCompiler
