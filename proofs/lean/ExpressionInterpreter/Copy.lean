import ExpressionInterpreter.Fetch

namespace ExpressionInterpreter
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase start assign finish Legal Protected Exit word base)
open ExpressionCompiler (region region_append region_preserve region_write extract live
  finishWord value lt ge plus previous less equal collect collected_literal fromRight
  shr BadHead classify broken step_drop next_token no_fault denied_heap replayHeap)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem size_test {xs r i p} (k : Keys xs r i p) (w : World)
    (hi : i ≤ xs.size) (small : xs.size ≤ 4096) :
    ∃ u, tick reader true (live 4 r w) = live (if xs.size < i+8 then 6 else 7) u w ∧
      Keys xs u i p := by
  have add : word i + 8 = word (i+8) := plus i 8
  have cut := less (by omega : xs.size ≤ 65536) (by omega : i+8 ≤ 65536) 6 7
  change ∃ u, unitStep _ true reader4 = _ ∧ _
  air_step [reader4,k.pos,k.n,add,cut]
  exact ⟨_,rfl,k.b,k.n,k.a,k.bad,k.lo,k.sp,k.pos⟩

theorem copy_setup {xs r i p} (k : Keys xs r i p) (w : World)
    (hi : i+8 ≤ xs.size) (small : xs.size ≤ 4096) :
    ∃ u, Path (live 4 r w) (live 9 u w) ∧ Keys xs u i p ∧ u 24 = some (word (i+8)) := by
  obtain ⟨u,e,j⟩ := size_test k w (by omega) small
  rw [if_neg (by omega)] at e
  have a : Path (live 7 u w) (live 8 u w) := .single rfl
  suffices ∃ v, unitStep (live 8 u w) true reader8 = live 9 v w ∧ Keys xs v i p ∧
      v 24 = some (word (i+8)) by
    obtain ⟨v,f,rest⟩ := this
    exact ⟨v,(Path.single e).trans (a.trans (.single f)),rest⟩
  have add : word i + 8 = word (i+8) := plus i 8
  air_step [reader8,j.pos,add]
  exact ⟨_,rfl,⟨j.b,j.n,j.a,j.bad,j.lo,j.sp,j.pos⟩,rfl⟩

theorem copy_test {xs r i p j} {w : World} (k : Keys xs r i p) (endAt : r 24 = some (word j))
    (hi : j ≤ 4096) (lo : i ≤ j) (pay : w.fuel ≠ 0) :
    ∃ u, tick reader true (live 9 r w) = live (if i < j then 10 else 11) u w.pay ∧
      Keys xs u i p ∧ u 24 = some (word j) := by
  have test := less (by omega : i ≤ 65536) (by omega : j ≤ 65536) 10 11
  change ∃ u, unitStep _ true reader9 = _ ∧ _
  air_step [reader9,k.pos,endAt,if_neg pay,test]
  exact ⟨_,rfl,⟨k.b,k.n,k.a,k.bad,k.lo,k.sp,k.pos⟩,endAt⟩

theorem copy_byte {xs r i p} {w : World} {out x}
    (k : Keys xs r i p) (m : Stack xs w.heap out) (pos : p = bottom xs + out.length)
    (room : out.length < xs.size) (get : (bytes xs)[i]? = some x) :
    ∃ u, tick reader true (live 10 r w) =
        live 9 u ((w.load (base+i) (UInt8.ofBitVec x)).store p (UInt8.ofBitVec x)) ∧
      Keys xs u (i+1) (p+1) ∧ u 24 = r 24 := by
  have hi := (List.getElem?_eq_some_iff.mp get).choose
  simp only [bytes,List.length_map,Array.length_toList] at hi
  have small : xs.size ≤ 4096 := m.small
  have addr : (word base + word i).toNat = base+i := by
    rw [plus,value (by unfold base;omega)]
  obtain ⟨sp,ok⟩ := m.address pos room
  have allowed : (w.load (base+i) (UInt8.ofBitVec x)).heap.writable p := ok
  have byte : UInt8.ofNat (word (UInt8.ofBitVec x).toNat).toNat = UInt8.ofBitVec x := by
    have := x.isLt
    change UInt8.ofNat (word x.toNat).toNat = _
    rw [value (by omega)]
    exact UInt8.toBitVec_inj.mp (by rw [UInt8.toBitVec_ofNat',BitVec.ofNat_toNat];rfl)
  have ii : word i + 1 = word (i+1) := plus i 1
  have pp : word p + 1 = word (p+1) := plus p 1
  change ∃ u, unitStep _ true reader10 = _ ∧ _
  air_step [reader10,k.b,k.pos,k.sp,addr,m.input i x get,sp,allowed,byte,ii,pp]
  exact ⟨_,rfl,⟨k.b,k.n,k.a,k.bad,k.lo,rfl,rfl⟩,rfl⟩

end ExpressionInterpreter
