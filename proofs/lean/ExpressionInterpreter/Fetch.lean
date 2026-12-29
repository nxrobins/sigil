import ExpressionInterpreter.Path

namespace ExpressionInterpreter
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase start assign finish Legal Protected Exit word base)
open ExpressionCompiler (region region_append region_preserve region_write extract live
  finishWord value lt ge plus previous less equal collect collected_literal fromRight
  shr BadHead classify broken step_drop next_token no_fault denied_heap replayHeap)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem Keys.loop {xs r i p} {w : World} (k : Keys xs r i p) (n : xs.size ≤ 4096)
    (hi : i ≤ xs.size) (pay : w.fuel ≠ 0) :
    ∃ r', tick reader true (live 1 r w) =
      live (if i < xs.size then 2 else 3) r' w.pay ∧ Keys xs r' i p := by
  change ∃ r', unitStep _ true reader1 = _ ∧ _
  have e : (if (if (word i).slt (word xs.size) then (1 : Word) else 0) = 0
      then 3 else 2) = (if i < xs.size then 2 else 3) := by
    by_cases l : i < xs.size
    · rw [lt (by omega) (by omega) l, if_pos l]
      decide
    rw [ge (by omega) (by omega) (by omega), if_neg l]
    decide
  air_step [reader1,k.pos,k.n,if_neg pay,e]
  refine ⟨_,rfl,?_⟩
  exact ⟨k.b,k.n,k.a,k.bad,k.lo,k.sp,k.pos⟩

theorem Keys.tag {xs r i p} {w : World} {ys x} (k : Keys xs r i p)
    (z : Stack xs w.heap ys) (get : (bytes xs)[i]? = some x) :
    ∃ r', tick reader true (live 2 r w) =
      live (if x.toNat = 0 then 4 else 5) r' (w.load (base+i) (UInt8.ofBitVec x)) ∧
      Keys xs r' (i+1) p ∧ r' 16 = some (word x.toNat) := by
  have hi := (List.getElem?_eq_some_iff.mp get).choose
  have len := z.small
  simp only [bytes,List.length_map,Array.length_toList] at hi
  have addr : (word base + word i).toNat = base+i := by
    unfold bound at len
    rw [plus,value (by unfold base;omega)]
  have e : (if (if word (UInt8.ofBitVec x).toNat = 0 then (1 : Word) else 0) = 0
      then 5 else 4) = (if x.toNat = 0 then 4 else 5) := by
    change (if (if word x.toNat = word 0 then (1 : Word) else 0) = 0
      then 5 else 4) = _
    have := x.isLt
    by_cases h : x.toNat = 0
    · rw [if_pos (congrArg word h),if_pos h]
      decide
    rw [if_neg (ExpressionCompiler.different (by omega) (by decide) h),if_neg h]
    decide
  change ∃ r', unitStep _ true reader2 = _ ∧ _
  air_step [reader2,k.pos,k.b,addr,z.input i x get,e]
  refine ⟨_,rfl,⟨k.b,k.n,k.a,k.bad,k.lo,k.sp,?_⟩,rfl⟩
  exact congrArg some (plus i 1)

def dispatch (x : Byte) : Nat := if x.toNat = 0 then 4 else 5

theorem fetch {xs i s r w} (a : Ready xs i s r w) {x : Byte} {rest : Bytes}
    (more : (bytes xs).drop i = x::rest) (pay : 1 ≤ w.fuel) :
    ∃ u v, Path (live 1 r w) (live (dispatch x) u v) ∧
      Keys xs u (i+1) (top xs s) ∧ u 16 = some (word x.toNat) ∧
      Stack xs v.heap (imageOf s) ∧ v.fuel+1 = w.fuel := by
  have get : (bytes xs)[i]? = some x := by
    rw [←Nat.add_zero i,←List.getElem?_drop,more];rfl
  have hi := (List.getElem?_eq_some_iff.mp get).choose
  simp only [bytes,List.length_map,Array.length_toList] at hi
  obtain ⟨t,e,k⟩ := a.keys.loop (w := w) a.mem.small (by omega) (by omega)
  rw [if_pos hi] at e
  obtain ⟨u,f,l,xv⟩ := k.tag (w := w.pay) a.mem get
  exact ⟨u,_,(Path.single e).trans (.single f),l,xv,a.mem,show w.fuel-1+1 = w.fuel by omega⟩

end ExpressionInterpreter
