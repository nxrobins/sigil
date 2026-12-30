import ExpressionInterpreter.Store

namespace ExpressionInterpreter
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase start assign finish Legal Protected Exit word base)
open ExpressionCompiler (region region_append region_preserve region_write extract live
  finishWord value lt ge plus previous less equal collect collected_literal fromRight
  shr BadHead classify broken step_drop next_token no_fault denied_heap replayHeap)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem store_all {xs i p r out} {w : World} (x : Word) (j n : Nat)
    (k : Keys xs r i p) (m : Stack xs w.heap out)
    (pos : p = bottom xs + out.length) (room : out.length+n ≤ xs.size)
    (stop : r 69 = some (word (p+n))) (a : r 41 = some (x.sshiftRight j))
    (amount : j+8*n = 64) (pay : n+1 ≤ w.fuel) :
    ∃ u v, Path (live 39 r w) (live 1 u v) ∧ Keys xs u i (p+n) ∧
      Stack xs v.heap (out++remaining x j n) ∧ v.fuel+(n+1) = w.fuel := by
  have lim := m.page
  induction n generalizing w r p out j with
  | zero =>
    obtain ⟨u,e,l,_,_⟩ := store_test (w := w) k a stop (by omega) (by omega) (by omega)
    rw [if_neg (by omega)] at e
    have last : Path (live 41 u w.pay) (live 1 u w.pay) := .single rfl
    rw [remaining,List.append_nil]
    exact ⟨_,_,(Path.single e).trans last,l,m,show w.fuel-1+1 = w.fuel by omega⟩
  | succ n ih =>
    obtain ⟨u,e,l,b,q⟩ := store_test (w := w) k a stop (by omega) (by omega) (by omega)
    rw [if_pos (by omega)] at e
    obtain ⟨v,f,t,d,g⟩ := store_byte (w := w.pay) l m x j (by omega) b pos (by omega)
    let w' := w.pay.store p (UInt8.ofBitVec (octet x j))
    have fuel : w'.fuel = w.fuel-1 := rfl
    have q' := g.trans q
    rw [show p+(n+1) = p+1+n by omega] at q'
    obtain ⟨r',y,path,key,mem,cost⟩ := ih (w := w') (j+8) t (m.push pos (by omega) _)
      (by simp [pos,Nat.add_assoc]) (by simp;omega) q' d (by omega) (by omega)
    refine ⟨r',y,(Path.single e).trans ((Path.single f).trans path),?_,?_,by omega⟩
    · rwa [show p+(n+1) = p+1+n by omega]
    simpa [remaining,List.append_assoc] using mem

theorem push_word {xs i s r x} {w : World} (k : Keys xs r i (top xs s))
    (m : Stack xs w.heap (imageOf s)) (a : r 41 = some x)
    (room : (imageOf s).length + 8 ≤ xs.size) (pay : 9 ≤ w.fuel) :
    Next (live 20 r w) xs i (x::s) 9 := by
  obtain ⟨u,e,j,b,stop⟩ := arm k a w
  obtain ⟨v,y,path,key,mem,cost⟩ := store_all (w := w) x 0 8 j m rfl room stop (by simpa using b) rfl pay
  refine ⟨v,y,(Path.single e).trans path,?_,mem,cost⟩
  rw [more]; exact key

end ExpressionInterpreter
