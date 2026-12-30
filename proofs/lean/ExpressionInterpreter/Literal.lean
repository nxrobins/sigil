import ExpressionInterpreter.Copy

namespace ExpressionInterpreter
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase start assign finish Legal Protected Exit word base)
open ExpressionCompiler (region region_append region_preserve region_write extract live
  finishWord value lt ge plus previous less equal collect collected_literal fromRight
  shr BadHead classify broken step_drop next_token no_fault denied_heap replayHeap)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem copy_all {xs r i p out tail} {w : World} (bs : Bytes)
    (k : Keys xs r i p) (m : Stack xs w.heap out)
    (pos : p = bottom xs + out.length) (room : out.length+bs.length ≤ xs.size)
    (endAt : r 24 = some (word (i+bs.length))) (hi : i+bs.length ≤ xs.size)
    (suffix : (bytes xs).drop i = bs ++ tail) (pay : bs.length+1 ≤ w.fuel) :
    ∃ u v, Path (live 9 r w) (live 1 u v) ∧ Keys xs u (i+bs.length) (p+bs.length) ∧
      Stack xs v.heap (out++bs) ∧ v.fuel+(bs.length+1) = w.fuel := by
  have small : xs.size ≤ 4096 := m.small
  induction bs generalizing w r i p out with
  | nil =>
    obtain ⟨u,e,j,_⟩ := copy_test (w := w) k endAt (by omega) (by omega) (by omega)
    rw [if_neg (by simp)] at e
    have last : Path (live 11 u w.pay) (live 1 u w.pay) := .single rfl
    rw [List.append_nil]
    exact ⟨_,_,(Path.single e).trans last,j,m,show w.fuel-1+(0+1) = w.fuel by omega⟩
  | cons x bs ih =>
    obtain ⟨u,e,j,stop⟩ := copy_test (w := w) k endAt (by omega) (by omega) (by omega)
    simp only [List.length_cons] at room hi pay stop e ⊢
    rw [if_pos (by omega)] at e
    rw [List.cons_append] at suffix
    have get : (bytes xs)[i]? = some x := by rw [←Nat.add_zero i,←List.getElem?_drop,suffix];rfl
    obtain ⟨v,f,l,g⟩ := copy_byte (w := w.pay) j m pos (by omega) get
    let w' := (w.pay.load (base+i) (UInt8.ofBitVec x)).store p (UInt8.ofBitVec x)
    have fuel : w'.fuel = w.fuel-1 := rfl
    have g2 := g.trans stop
    rw [show i+(bs.length+1) = i+1+bs.length by omega] at g2
    obtain ⟨r',q,run,key,mem,used⟩ := ih (w := w') l (m.push pos (by omega) x)
      (by simp [pos,Nat.add_assoc]) (by simp;omega) g2 (by omega) (step_drop suffix) (by omega)
    refine ⟨r',q,(Path.single e).trans ((Path.single f).trans run),?_,?_,by omega⟩
    · rwa [show i+(bs.length+1) = i+1+bs.length by omega,
        show p+(bs.length+1) = p+1+bs.length by omega]
    simpa [List.append_assoc] using mem

theorem literal {xs i s r w} {x : Word} {tail} (a : Ready xs i s r w)
    (more : (bytes xs).drop i = 0 :: (little x ++ tail))
    (hi : i+9 ≤ xs.size) (pay : 10 ≤ w.fuel) :
    Next (live 1 r w) xs (i+9) (x::s) 10 := by
  have room := a.used
  obtain ⟨u,v,e,k,_,z,c⟩ := fetch a more (by omega)
  obtain ⟨b,f,j,stop⟩ := copy_setup k v hi z.small
  obtain ⟨r',w',run,key,buf,cost⟩ := copy_all (w := v) (little x) j z
    rfl (show (imageOf s).length+8 ≤ _ by omega) stop hi (step_drop more) (show 8+1 ≤ v.fuel by omega)
  refine ⟨r',w',e.trans (f.trans run),?_,buf,?_⟩
  · rw [ExpressionInterpreter.more];exact key
  change w'.fuel+9 = v.fuel at cost
  change w'.fuel+10 = w.fuel; omega

theorem truncated {xs i s r w} {tail : Bytes} (a : Ready xs i s r w)
    (more : (bytes xs).drop i = 0 :: tail) (n : i+(tail.length+1) = xs.size)
    (short : tail.length < 8) (paid : w.fuel = 1) : Returns (live 1 r w) bad := by
  obtain ⟨u,v,e,k,_,z,c⟩ := fetch a more (by omega)
  obtain ⟨b,f,j⟩ := size_test k v (by omega) z.small
  rw [if_pos (by omega)] at f
  exact Returns.before (e.trans (.single f)) (error z j (by omega) rfl)

end ExpressionInterpreter
