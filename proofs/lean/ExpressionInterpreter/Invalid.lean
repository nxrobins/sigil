import ExpressionInterpreter.Actions
import ExpressionInterpreter.Literal

namespace ExpressionInterpreter
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase start assign finish Legal Protected Exit word base)
open ExpressionCompiler (region region_append region_preserve region_write extract live
  finishWord value lt ge plus previous less equal collect collected_literal fromRight
  shr BadHead classify broken step_drop next_token no_fault denied_heap replayHeap)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def popCost : List Word → Nat
  | [] => 0
  | [_] => 9
  | _::_::_ => 18

theorem missing {xs i r w tail} {x : Byte} (a : Ready xs i [] r w)
    (head : (bytes xs).drop i = x :: tail) (nz : x.toNat ≠ 0)
    (paid : w.fuel = 1) : Returns (live 1 r w) bad := by
  obtain ⟨u,v,e,k,_,m,c⟩ := fetch a head (by omega)
  rw [dispatch,if_neg nz] at e
  have := m.page
  obtain ⟨b,f,j,_⟩ := right_test k v (by change bottom xs ≤ _;omega) (Nat.le_refl _)
  rw [if_pos (show top xs [] = bottom xs from rfl)] at f
  exact Returns.before (e.trans (.single f)) (error m j (by omega) rfl)

theorem insufficient {xs i y r w tail} {x : Byte} (a : Ready xs i [y] r w)
    (head : (bytes xs).drop i = x :: tail) (gt : 3 ≤ x.toNat)
    (hi : i+1 ≤ xs.size) (paid : w.fuel = 10) : Returns (live 1 r w) bad := by
  have room := a.used
  have := x.isLt
  obtain ⟨u,v,e,k,tag,m,c⟩ := fetch a head (by omega)
  rw [dispatch,if_neg (by omega)] at e
  obtain ⟨b,q,f,l,_,_,mem,d⟩ := start_right (w := v) k m (by omega) tag (by omega) (by omega)
  rw [if_neg (by omega)] at f
  have := m.page
  obtain ⟨h,g,j,_,_⟩ := left_test l q (by change bottom xs ≤ _;omega) (Nat.le_refl _)
  rw [if_pos (show top xs [] = bottom xs from rfl)] at g
  exact Returns.before (e.trans (f.trans (.single g))) (error mem j (by omega) rfl)

theorem unknown {xs i s r w tail} {t : Byte} (a : Ready xs i s r w)
    (head : (bytes xs).drop i = t :: tail) (gt : 8 < t.toNat)
    (hi : i+1 ≤ xs.size) (paid : w.fuel = popCost s+1) : Returns (live 1 r w) bad := by
  match s with
  | [] => exact missing a head (by omega) paid
  | [_] => exact insufficient a head (by omega) hi paid
  | y::x::s =>
    change w.fuel = 19 at paid
    have room := a.used
    have := t.isLt
    obtain ⟨u,v,e,k,tag,m,c⟩ := fetch a head (by omega)
    rw [dispatch,if_neg (by omega)] at e
    obtain ⟨b,q,f,l,t',z,mem,d⟩ := start_right (w := v) k m (by omega) tag (by omega) (by omega)
    rw [if_neg (by omega)] at f
    simp only [footprint,List.length_cons] at room
    obtain ⟨h,j,g,key,code,right,left,stk,cost⟩ := start_left (w := q) l mem
      (by rw [footprint,List.length_cons];omega) t' z (by omega)
    obtain ⟨r',step,args⟩ := branch ⟨key,code,by omega,right,left⟩ j
    have no : route t.toNat = 38 := by unfold route;repeat' rw [if_neg (by omega)]
    rw [no] at step
    exact Returns.before (e.trans (f.trans (g.trans step))) (error stk args.keys (by omega) rfl)

end ExpressionInterpreter
