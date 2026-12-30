import ExpressionInterpreter.Path

namespace ExpressionInterpreter
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase start assign finish Legal Protected Exit word base)
open ExpressionCompiler (region region_append region_preserve region_write extract live
  finishWord value lt ge plus previous less equal collect collected_literal fromRight
  shr BadHead classify broken step_drop next_token no_fault denied_heap replayHeap)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem arm {xs i p r x} (k : Keys xs r i p) (a : r 41 = some x) (w : World) :
    ∃ u, tick reader true (live 20 r w) = live 39 u w ∧ Keys xs u i p ∧
      u 41 = some x ∧ u 69 = some (word (p+8)) := by
  have add : word p + 8 = word (p+8) := plus p 8
  change ∃ u, unitStep _ true reader20 = _ ∧ _
  air_step [reader20,k.sp,add]
  exact ⟨_,rfl,⟨k.b,k.n,k.a,k.bad,k.lo,k.sp,k.pos⟩,a,rfl⟩

theorem store_test {xs i p r q x} {w : World} (k : Keys xs r i p) (a : r 41 = some x)
    (stop : r 69 = some (word q)) (lo : p ≤ q) (hi : q ≤ 65536) (pay : w.fuel ≠ 0) :
    ∃ u, tick reader true (live 39 r w) = live (if p < q then 40 else 41) u w.pay ∧
      Keys xs u i p ∧ u 41 = some x ∧ u 69 = some (word q) := by
  have br := less (by omega : p ≤ 65536) hi 40 41
  change ∃ u, unitStep _ true reader39 = _ ∧ _
  air_step [reader39,k.sp,stop,if_neg pay,br]
  exact ⟨_,rfl,⟨k.b,k.n,k.a,k.bad,k.lo,k.sp,k.pos⟩,a,stop⟩

theorem store_byte {xs i p r out} {w : World} (k : Keys xs r i p) (m : Stack xs w.heap out)
    (x : Word) (j : Nat) (small : j ≤ 56) (a : r 41 = some (x.sshiftRight j))
    (pos : p = bottom xs + out.length) (room : out.length < xs.size) :
    ∃ u, tick reader true (live 40 r w) =
        live 39 u (w.store p (UInt8.ofBitVec (octet x j))) ∧
      Keys xs u i (p+1) ∧ u 41 = some (x.sshiftRight (j+8)) ∧ u 69 = r 69 := by
  have add : word p + 1 = word (p+1) := plus p 1
  obtain ⟨addr,write⟩ := m.address pos room
  have step : (x.sshiftRight j).sshiftRight ((8 : Word).toNat % 64) =
      x.sshiftRight (j+8) := shr x j 8
  change ∃ u, unitStep _ true reader40 = _ ∧ _
  air_step [reader40,k.sp,a,addr,write,octet_store x small,add,step]
  exact ⟨_,rfl,⟨k.b,k.n,k.a,k.bad,k.lo,rfl,k.pos⟩,rfl,rfl⟩

def remaining (x : Word) (j : Nat) : Nat → Bytes
  | 0 => []
  | n+1 => octet x j :: remaining x (j+8) n

end ExpressionInterpreter
