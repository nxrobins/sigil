import ExpressionInterpreter.Consume

namespace ExpressionInterpreter
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase start assign finish Legal Protected Exit word base)
open ExpressionCompiler (region region_append region_preserve region_write extract live
  finishWord value lt ge plus previous less equal collect collected_literal fromRight
  shr BadHead classify broken step_drop next_token no_fault denied_heap replayHeap)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem height_test {xs i r s} (k : Keys xs r i (top xs s)) (w : World)
    (page : bottom xs + xs.size ≤ 65536) (small : xs.size ≤ 4096)
    (fit : (imageOf s).length ≤ xs.size) :
    ∃ u, tick reader true (live 3 r w) = live (if s.length = 1 then 42 else 43) u w ∧
      Keys xs u i (top xs s) := by
  have lo : bottom xs+8 ≤ 65536 := by unfold bottom ptr base;omega
  have hi : top xs s ≤ 65536 := by unfold top;omega
  have br := equal hi lo 42 43
  have eq : top xs s = bottom xs+8 ↔ s.length = 1 := by rw [top,footprint];omega
  simp only [eq] at br
  have add : word (bottom xs)+8 = word (bottom xs+8) := plus _ 8
  change ∃ u, unitStep _ true reader3 = _ ∧ _
  air_step [reader3,k.lo,k.sp,add,br]
  exact ⟨_,rfl,⟨k.b,k.n,k.a,k.bad,k.lo,k.sp,k.pos⟩⟩

theorem finish_empty {xs i s r w} (a : Ready xs i s r w)
    (endAt : i = xs.size) (paid : w.fuel = finalCost s) :
    Returns (live 1 r w) (resume [] s) := by
  have small : xs.size ≤ 4096 := a.mem.small
  have pay : 1 ≤ w.fuel := by
    rw [paid]
    match s with | [] | [_] | _::_::_ => simp [finalCost] <;> omega
  have fit := endAt ▸ a.used
  obtain ⟨t,e,k⟩ := a.keys.loop (w := w) small (by omega) (by omega)
  rw [if_neg (by omega)] at e
  obtain ⟨u,f,j⟩ := height_test k w.pay a.mem.page small fit
  rw [last]
  match s with
  | [] | _::_::_ =>
    rw [if_neg (by simp)] at f
    simp only [finalCost] at paid
    exact Returns.before ((Path.single e).trans (.single f))
      (error a.mem j (show w.fuel-1 = 0 by omega) rfl)
  | [x] =>
    rw [if_pos (by simp)] at f
    rw [finalCost] at paid
    obtain ⟨v,q,g,l,_,wordEq,z,c⟩ := pop_word (w := w.pay) .answer j a.mem fit (by simp)
      (show 9 ≤ w.fuel-1 by omega)
    change q.fuel+9 = w.fuel-1 at c
    exact Returns.before ((Path.single e).trans ((Path.single f).trans g))
      (print_word (w := q) (x := x) l wordEq z (by omega))

end ExpressionInterpreter
