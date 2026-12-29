import ExpressionInterpreter.Digits

namespace ExpressionInterpreter
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase start assign finish Legal Protected Exit word base)
open ExpressionCompiler (region region_append region_preserve region_write extract live
  finishWord value lt ge plus previous less equal collect collected_literal fromRight
  shr BadHead classify broken step_drop next_token no_fault denied_heap replayHeap)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem write_high {xs p r x n ys} {w : World} (k : Output xs r x p)
    (a : r 86 = some (negative n)) (z : Line xs w.heap p ys)
    (hi : n ≤ 2^63) (lo : ptr xs + width n + 1 ≤ p) (pay : w.fuel = width n + 1) :
    ∃ u v q, Path (live 50 r w) (live 52 u v) ∧ Output xs u x q ∧
      Line xs v.heap q (high n ++ ys) ∧ ptr xs + 1 ≤ q ∧ v.fuel = 0 := by
  induction n using Nat.strongRecOn generalizing w p ys r with
  | ind n ih =>
    obtain ⟨u,e,key,b⟩ := digit_test (w := w) k a hi (by omega)
    by_cases h : n = 0
    · rw [if_pos h] at e
      rw [width,if_pos h] at pay lo
      rw [high,if_pos h,List.nil_append]
      exact ⟨_,_,_,.single e,key,z,by omega,show w.fuel-1 = 0 by omega⟩
    rw [if_neg h] at e
    rw [width,if_neg h,(decimal n).1] at pay lo
    obtain _|p := p
    · omega
    obtain ⟨r',w',f,l,c,m,d⟩ := next_digit (w := w.pay) key b z hi (by omega)
    change w'.fuel = w.fuel-1 at d
    obtain ⟨s,t,q,path,out,buf,room,fuel⟩ := ih (n/10) (by omega) l c m
      (by omega) (by omega) (by omega)
    rw [high,if_neg h,(decimal n).2,List.append_assoc]
    exact ⟨_,_,_,(Path.single e).trans ((Path.single f).trans path),out,buf,room,fuel⟩

theorem set_sign {xs i p r x} (k : Keys xs r i p) (raw : r 80 = some x)
    (w : World) :
    ∃ u, Path (live 46 r w) (live 49 u w) ∧ Keys xs u i p ∧ u 80 = some x ∧
      u 86 = some (negative x.toInt.natAbs) := by
  have br : (if (if (0 : Word).slt x then (1 : Word) else 0) = 0 then 48 else 47) =
      (if x.toInt > 0 then 47 else 48) := by
    simp [BitVec.slt_iff_toInt_lt];split <;> split <;> first | rfl | omega
  have test : ∃ u, unitStep (live 46 r w) true reader46 =
      live (if x.toInt > 0 then 47 else 48) u w ∧ Keys xs u i p ∧ u 80 = some x ∧
        u 86 = some x := by
    air_step [reader46,raw,br]
    exact ⟨_,rfl,⟨k.b,k.n,k.a,k.bad,k.lo,k.sp,k.pos⟩,raw,rfl⟩
  obtain ⟨u,e,j,h,a⟩ := test
  rw [←magnitude]
  by_cases pos : x.toInt > 0
  · rw [if_pos pos] at e ⊢
    have step : ∃ v, unitStep (live 47 u w) true reader47 = live 49 v w ∧
        Keys xs v i p ∧ v 80 = some x ∧ v 86 = some (0#64-x) := by
      air_step [reader47,h]
      exact ⟨_,rfl,⟨j.b,j.n,j.a,j.bad,j.lo,j.sp,j.pos⟩,h,rfl⟩
    obtain ⟨v,f,rest⟩ := step
    exact ⟨_,(Path.single (s := live 46 r w) e).trans (.single f),rest⟩
  rw [if_neg pos] at e ⊢
  exact ⟨u,(Path.single (s := live 46 r w) e).trans (.single rfl),j,h,a⟩

end ExpressionInterpreter
