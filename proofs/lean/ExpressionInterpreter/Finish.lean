import ExpressionInterpreter.Decimal

namespace ExpressionInterpreter
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase start assign finish Legal Protected Exit word base)
open ExpressionCompiler (region region_append region_preserve region_write extract live
  finishWord value lt ge plus previous less equal collect collected_literal fromRight
  shr BadHead classify broken step_drop next_token no_fault denied_heap replayHeap)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem pack {xs p r ys x} {w : World} (k : Output xs r x p)
    (z : Line xs w.heap p ys) (paid : w.fuel = 0) : Returns (live 55 r w) ys := by
  have size : word (bottom xs) - word p = word ys.length := by
    rw [←z.stop,←plus,BitVec.add_comm,BitVec.add_sub_cancel]
  have done : ∃ u, unitStep (live 55 r w) true reader55 =
      ⟨.done (finishWord p ys.length),u,w.send (finishWord p ys.length)⟩ := by
    air_step [reader55,k.pos,k.stop,size]
    exact ⟨_,rfl⟩
  obtain ⟨u,e⟩ := done
  exact ⟨_,.single e,paid,extract (z.stop ▸ z.page) rfl z.data⟩

theorem sign {xs p r ys x} {w : World} (k : Output xs r x p)
    (z : Line xs w.heap p ys) (space : ptr xs + 1 ≤ p) (paid : w.fuel = 0) :
    Returns (live 52 r w) (if x.toInt < 0 then 45::ys else ys) := by
  have test : ∃ u, unitStep (live 52 r w) true reader52 =
      live (if x.toInt < 0 then 53 else 54) u w ∧ Output xs u x p := by
    air_step [reader52,k.raw,sign_bit]
    exact ⟨_,rfl,⟨k.stop,k.raw,k.pos⟩⟩
  obtain ⟨u,e,j⟩ := test
  by_cases neg : x.toInt < 0
  · rw [if_pos neg] at e ⊢
    obtain _|p := p
    · omega
    obtain ⟨addr,write⟩ := z.write (by omega)
    have step : ∃ v, unitStep (live 53 u w) true reader53 =
        live 55 v (w.store p (UInt8.ofBitVec 45)) ∧ Output xs v x p := by
      air_step [reader53,j.pos,previous,addr,write]
      exact ⟨_,rfl,⟨j.stop,j.raw,rfl⟩⟩
    obtain ⟨v,f,l⟩ := step
    exact Returns.before ((Path.single (s := live 52 r w) e).trans (.single f))
      (pack (w := w.store p (UInt8.ofBitVec 45)) l (z.prepend (by omega) 45) paid)
  rw [if_neg neg] at e ⊢
  have skip : Path (live 54 u w) (live 55 u w) := .single rfl
  exact Returns.before ((Path.single (s := live 52 r w) e).trans skip) (pack j z paid)

theorem print_word {xs i p r x} {w : World} (k : Keys xs r i p) (raw : r 80 = some x)
    (z : Stack xs w.heap []) (pay : w.fuel = count x.toInt.natAbs) :
    Returns (live 46 r w) (line x) := by
  have size : count x.toInt.natAbs ≤ 19 := (positions x).2
  have hi : x.toInt.natAbs ≤ 2^63 := by
    have := BitVec.le_toInt x
    have := BitVec.toInt_lt (x := x)
    omega
  obtain ⟨u,e,j,wordEq,a⟩ := set_sign k raw w
  obtain ⟨v,q,f,l,b,m,d⟩ := first_digit (w := w) j wordEq a z hi
  have fact := decimal x.toInt.natAbs
  obtain ⟨_,_,_,path,out,buf,room,fuel⟩ := write_high (w := q) l b m
    (by omega) (by omega) (by omega)
  rw [←signed_line,fact.2,List.append_assoc]
  exact Returns.before (e.trans ((Path.single f).trans path)) (sign out buf room fuel)

end ExpressionInterpreter
