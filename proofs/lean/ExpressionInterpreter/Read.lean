import ExpressionInterpreter.Pop

namespace ExpressionInterpreter
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase start assign finish Legal Protected Exit word base)
open ExpressionCompiler (region region_append region_preserve region_write extract live
  finishWord value lt ge plus previous less equal collect collected_literal fromRight
  shr BadHead classify broken step_drop next_token no_fault denied_heap replayHeap)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem pop_byte {xs r i p} {w : World} {x : Word} {y : Byte}
    (t : Kind) (k : Keys xs r i (p+1)) (a : r t.acc = some x)
    (hi : p+1 ≤ 65536) (mem : w.heap.read p = some (UInt8.ofBitVec y)) :
    ∃ u, tick reader true (live t.body r w) =
      live t.test u (w.load p (UInt8.ofBitVec y)) ∧ Keys xs u i p ∧
      Keep t r u ∧ u t.limit = r t.limit ∧ u t.acc = some (x*256 + word y.toNat) := by
  have addr := value (by omega : p ≤ 65536)
  cases t with
  | right =>
    change r 33 = _ at a
    change ∃ u, unitStep _ true reader16 = _ ∧ _
    air_step [reader16,k.sp,previous,a,addr,mem]
    exact ⟨_,rfl,⟨k.b,k.n,k.a,k.bad,k.lo,rfl,k.pos⟩,⟨rfl,by simp⟩,rfl,rfl⟩
  | left =>
    change r 47 = _ at a
    change ∃ u, unitStep _ true reader25 = _ ∧ _
    air_step [reader25,k.sp,previous,a,addr,mem]
    exact ⟨_,rfl,⟨k.b,k.n,k.a,k.bad,k.lo,rfl,k.pos⟩,⟨rfl,fun _ => rfl⟩,rfl,rfl⟩
  | answer =>
    change r 80 = _ at a
    change ∃ u, unitStep _ true reader45 = _ ∧ _
    air_step [reader45,k.sp,previous,a,addr,mem]
    exact ⟨_,rfl,⟨k.b,k.n,k.a,k.bad,k.lo,rfl,k.pos⟩,⟨rfl,fun _ => rfl⟩,rfl,rfl⟩

-- Read the little-endian word from its high end. Keep accumulates
-- preservation of the tag and of the first operand during a second pop.
theorem backward {xs r i p} {w : World} (t : Kind) (todo done : Bytes)
    (k : Keys xs r i (p+todo.length)) (lim : r t.limit = some (word p))
    (a : r t.acc = some (collect done)) (hi : p+todo.length ≤ 65536)
    (mem : region w.heap p (todo++done)) (pay : todo.length+1 ≤ w.fuel) :
    ∃ u v, Path (live t.test r w) (live t.exit u v) ∧ Keys xs u i p ∧
      Keep t r u ∧ u t.acc = some (collect (todo++done)) ∧
      v.heap = w.heap ∧ v.fuel+(todo.length+1) = w.fuel := by
  induction todo using fromRight generalizing done r w with
  | nil =>
    obtain ⟨u,e,j,m,_,acc⟩ := pop_test (w := w) t k lim a hi (by omega) (by omega)
    rw [if_neg (by simp)] at e
    exact ⟨_,_,.single e,j,m,acc,rfl,show w.fuel-1+1 = w.fuel by omega⟩
  | snoc bs x ih =>
    have len : (bs++[x]).length = bs.length+1 := by simp
    rw [len] at k hi pay
    rw [←Nat.add_assoc] at k hi
    obtain ⟨u,e,j,m,l,b⟩ := pop_test (w := w) t k lim a hi (by omega) (by omega)
    rw [if_pos (by omega)] at e
    rw [List.append_assoc] at mem
    have load := mem bs.length x (by rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self];rfl)
    obtain ⟨v,f,j',m',l',b'⟩ := pop_byte (w := w.pay) t j b hi load
    let w' := w.pay.load (p+bs.length) (UInt8.ofBitVec x)
    have fuel : w'.fuel = w.fuel-1 := rfl
    obtain ⟨r',q,path,key,keep,wordEq,heap,cost⟩ := ih (w := w') (x::done) j' (l'.trans l)
      b' (by omega) mem (by omega)
    rw [len,List.append_assoc]
    exact ⟨_,_,(Path.single e).trans ((Path.single f).trans path),key,
      m.trans (m'.trans keep),wordEq,heap,by omega⟩

theorem pop_word {xs r i x s} {w : World} (t : Kind) (k : Keys xs r i (top xs (x::s)))
    (m : Stack xs w.heap (imageOf (x::s))) (used : (imageOf (x::s)).length ≤ xs.size)
    (last : t = .answer → s = []) (pay : 9 ≤ w.fuel) :
    ∃ u v, Path (live t.enter r w) (live t.exit u v) ∧ Keys xs u i (top xs s) ∧
      Keep t r u ∧ u t.acc = some x ∧ Stack xs v.heap (imageOf s) ∧ v.fuel+9 = w.fuel := by
  rw [more] at k
  have hi : top xs s+8 ≤ 65536 := by rw [←more xs x s,top];have := m.page;omega
  obtain ⟨u,e,j,n,l,a⟩ := init_pop t k w (by intro h;rw [last h];rfl)
  obtain ⟨rest,mem⟩ := m.pop
  obtain ⟨v,q,f,m',keep,acc,heap,cost⟩ := backward (w := w) t (little x) [] j l a hi
    (by rw [List.append_nil];exact mem) pay
  rw [List.append_nil,collected_literal] at acc
  exact ⟨_,_,(Path.single e).trans f,m',n.trans keep,acc,heap.symm ▸ rest,cost⟩

end ExpressionInterpreter
