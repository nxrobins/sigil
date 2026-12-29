import ExpressionInterpreter.Line

namespace ExpressionInterpreter
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase start assign finish Legal Protected Exit word base)
open ExpressionCompiler (region region_append region_preserve region_write extract live
  finishWord value lt ge plus previous less equal collect collected_literal fromRight
  shr BadHead classify broken step_drop next_token no_fault denied_heap replayHeap)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

open Lean.Parser.Tactic in
macro "decimal_step" "[" ts:simpLemma,* "]" : tactic => `(tactic|
  simp only [unitStep, live, List.foldl_cons, List.foldl_nil, exec, charge,
    BufferCore.exec, finish, assign, readReg, extraValue, BufferCore.Bin.eval,
    Option.bind_eq_bind, Option.bind_some, Nat.reduceEqDiff,↓reduceIte,
    $ts,*])

structure Output (xs : Array UInt8) (r : Regs) (x : Word) (p : Nat) : Prop where
  stop : r 11 = some (word (bottom xs))
  raw : r 80 = some x
  pos : r 90 = some (word p)

theorem first_digit {xs i p r x n} {w : World} (k : Keys xs r i p)
    (raw : r 80 = some x) (a : r 86 = some (negative n))
    (z : Stack xs w.heap []) (hi : n ≤ 2^63) :
    ∃ u v, tick reader true (live 49 r w) = live 50 u v ∧
      Output xs u x (ptr xs+19) ∧ u 86 = some (negative (n/10)) ∧
      Line xs v.heap (ptr xs+19) [ascii n,10] ∧ v.fuel = w.fuel := by
  have empty : Line xs w.heap (ptr xs+20+1) [] := blank z
  obtain ⟨v1,h1⟩ := empty.write (by omega)
  have line := empty.prepend (by omega) 10
  obtain ⟨v2,h2⟩ := line.write (by omega)
  have startAt : word (ptr xs)+19 = word (ptr xs+19) := plus _ 19
  have endAt : word (ptr xs+19)+1 = word (ptr xs+20) := plus _ 1
  have lf : UInt8.ofNat (10 : Word).toNat = UInt8.ofBitVec 10 := rfl
  have digitEq : UInt8.ofNat ((48 : Word) - negative (n%10)).toNat =
      UInt8.ofBitVec (ascii n) := store_digit hi
  change ∃ u v, unitStep _ true reader49 = _ ∧ _
  decimal_step [reader49,k.a,a,startAt,endAt,v1,v2,h1,lf,World.store,h2,
    (signed_ops hi).1,(signed_ops hi).2,digitEq]
  exact ⟨_,_,rfl,⟨k.lo,raw,rfl⟩,rfl,line.prepend (by omega) (ascii n),rfl⟩

theorem digit_test {xs p r x n} {w : World} (k : Output xs r x p)
    (a : r 86 = some (negative n)) (hi : n ≤ 2^63) (pay : w.fuel ≠ 0) :
    ∃ u, tick reader true (live 50 r w) = live (if n = 0 then 52 else 51) u w.pay ∧
      Output xs u x p ∧ u 86 = some (negative n) := by
  have br : (if (if (negative n).slt 0 then (1 : Word) else 0) = 0 then 52 else 51) =
      (if n = 0 then 52 else 51) := by
    rw [sign_bit,range hi];split <;> split <;> first | rfl | omega
  change ∃ u, unitStep _ true reader50 = _ ∧ _
  air_step [reader50,a,if_neg pay,br]
  exact ⟨_,rfl,⟨k.stop,k.raw,k.pos⟩,a⟩

theorem next_digit {xs p r x n ys} {w : World} (k : Output xs r x (p+1))
    (a : r 86 = some (negative n)) (z : Line xs w.heap (p+1) ys)
    (hi : n ≤ 2^63) (lo : ptr xs ≤ p) :
    ∃ u v, tick reader true (live 51 r w) = live 50 u v ∧
      Output xs u x p ∧ u 86 = some (negative (n/10)) ∧
      Line xs v.heap p (ascii n::ys) ∧ v.fuel = w.fuel := by
  obtain ⟨addr,write⟩ := z.write lo
  have digitEq : UInt8.ofNat ((48 : Word) - negative (n%10)).toNat =
      UInt8.ofBitVec (ascii n) := store_digit hi
  change ∃ u v, unitStep _ true reader51 = _ ∧ _
  decimal_step [reader51,k.pos,previous,a,addr,write,(signed_ops hi).1,
    (signed_ops hi).2,digitEq]
  exact ⟨_,_,rfl,⟨k.stop,k.raw,rfl⟩,rfl,z.prepend lo (ascii n),rfl⟩

end ExpressionInterpreter
