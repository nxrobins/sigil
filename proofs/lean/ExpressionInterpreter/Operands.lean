import ExpressionInterpreter.Read
import ExpressionInterpreter.Fetch
import ExpressionInterpreter.Push

namespace ExpressionInterpreter
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase start assign finish Legal Protected Exit word base)
open ExpressionCompiler (region region_append region_preserve region_write extract live
  finishWord value lt ge plus previous less equal collect collected_literal fromRight
  shr BadHead classify broken step_drop next_token no_fault denied_heap replayHeap)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem right_test {xs i p r} (k : Keys xs r i p) (w : World)
    (hi : p ≤ 65536) (lo : bottom xs ≤ p) :
    ∃ u, tick reader true (live 5 r w) = live (if p = bottom xs then 12 else 13) u w ∧
      Keys xs u i p ∧ u 16 = r 16 := by
  have br := equal hi (by omega : bottom xs ≤ 65536) 12 13
  change ∃ u, unitStep _ true reader5 = _ ∧ _
  air_step [reader5,k.sp,k.lo,br]
  exact ⟨_,rfl,⟨k.b,k.n,k.a,k.bad,k.lo,k.sp,k.pos⟩,rfl⟩

theorem left_test {xs i p r} (k : Keys xs r i p) (w : World)
    (hi : p ≤ 65536) (lo : bottom xs ≤ p) :
    ∃ u, tick reader true (live 19 r w) = live (if p = bottom xs then 21 else 22) u w ∧
      Keys xs u i p ∧ u 16 = r 16 ∧ u 33 = r 33 := by
  have br := equal hi (by omega : bottom xs ≤ 65536) 21 22
  change ∃ u, unitStep _ true reader19 = _ ∧ _
  air_step [reader19,k.sp,k.lo,br]
  exact ⟨_,rfl,⟨k.b,k.n,k.a,k.bad,k.lo,k.sp,k.pos⟩,rfl,rfl⟩

theorem arity {xs i p r tag} (k : Keys xs r i p) (w : World) (code : r 16 = some (word tag))
    (hi : tag ≤ 65536) :
    ∃ u, tick reader true (live 17 r w) = live (if tag < 3 then 18 else 19) u w ∧
      Keys xs u i p ∧ u 16 = some (word tag) ∧ u 33 = r 33 := by
  have br : (if (if (word tag).slt 3 then (1 : Word) else 0) = 0 then 19 else 18) =
      (if tag < 3 then 18 else 19) := less hi (by decide : 3 ≤ 65536) _ _
  change ∃ u, unitStep _ true reader17 = _ ∧ _
  air_step [reader17,code,br]
  exact ⟨_,rfl,⟨k.b,k.n,k.a,k.bad,k.lo,k.sp,k.pos⟩,code,rfl⟩

theorem start_right {xs i y s r tag} {w : World} (k : Keys xs r i (top xs (y::s)))
    (m : Stack xs w.heap (imageOf (y::s))) (used : (imageOf (y::s)).length ≤ xs.size)
    (code : r 16 = some (word tag)) (hi : tag ≤ 65536) (pay : 9 ≤ w.fuel) :
    ∃ u v, Path (live 5 r w) (live (if tag < 3 then 18 else 19) u v) ∧
      Keys xs u i (top xs s) ∧ u 16 = some (word tag) ∧ u 33 = some y ∧
      Stack xs v.heap (imageOf s) ∧ v.fuel+9 = w.fuel := by
  have lim := m.page
  obtain ⟨u,e,j,t⟩ := right_test k w (by unfold top;omega) (by unfold top;omega)
  rw [if_neg (by rw [more,top];omega)] at e
  have f : Path (live 13 u w) (live 14 u w) := .single rfl
  obtain ⟨v,q,g,l,keep,a,z,c⟩ := pop_word (w := w) .right j m used (by simp) pay
  obtain ⟨b,h,key,tag',y'⟩ := arity l q (keep.tag.trans (t.trans code)) hi
  exact ⟨_,_,(Path.single e).trans (f.trans (g.trans (.single h))),key,tag',y'.trans a,z,c⟩

theorem start_left {xs i x s r tag y} {w : World} (k : Keys xs r i (top xs (x::s)))
    (m : Stack xs w.heap (imageOf (x::s))) (used : (imageOf (x::s)).length ≤ xs.size)
    (code : r 16 = some (word tag)) (right : r 33 = some y) (pay : 9 ≤ w.fuel) :
    ∃ u v, Path (live 19 r w) (live 26 u v) ∧
      Keys xs u i (top xs s) ∧ u 16 = some (word tag) ∧ u 33 = some y ∧ u 47 = some x ∧
      Stack xs v.heap (imageOf s) ∧ v.fuel+9 = w.fuel := by
  have lim := m.page
  obtain ⟨u,e,j,t,b⟩ := left_test k w (by unfold top;omega) (by unfold top;omega)
  rw [if_neg (by rw [more,top];omega)] at e
  have f : Path (live 22 u w) (live 23 u w) := .single rfl
  obtain ⟨v,q,g,l,keep,a,z,c⟩ := pop_word (w := w) .left j m used (by simp) pay
  exact ⟨_,_,(Path.single e).trans (f.trans g),l,keep.tag.trans (t.trans code),
    (keep.right rfl).trans (b.trans right),a,z,c⟩

end ExpressionInterpreter
