import ExpressionCompiler.Fields

namespace ExpressionCompiler
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase start assign finish Legal Protected Exit word base)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem complete_fields {w : World} {p n : Nat} {r : Regs}
    (a : r 2 = some (word p)) (pc : r 15 = some (word (p+36+n)))
    (lo : w.heap.floor = p) (limit : w.heap.top ≤ 65536) (fits : p+36+n < w.heap.top) :
    ∃ u, let pack := finishWord p (n+37)
         let out := stores w (p+30) (fields n)
         finish (trailer.foldl exec (live 31 r w)) (.ret 250) =
           ⟨.done pack,u,(out.store (p+36+n) 11).send pack⟩ := by
  have h30 : (word p + 30).toNat = p+30 ∧ w.heap.writable (p+30) :=
    header_addr lo limit fits 30 (by decide)
  have h31 : (word p + 31).toNat = p+31 ∧ w.heap.writable (p+31) :=
    header_addr lo limit fits 31 (by decide)
  have h32 : (word p + 32).toNat = p+32 ∧ w.heap.writable (p+32) :=
    header_addr lo limit fits 32 (by decide)
  have h33 : (word p + 33).toNat = p+33 ∧ w.heap.writable (p+33) :=
    header_addr lo limit fits 33 (by decide)
  have h34 : (word p + 34).toNat = p+34 ∧ w.heap.writable (p+34) :=
    header_addr lo limit fits 34 (by decide)
  have h35 : (word p + 35).toNat = p+35 ∧ w.heap.writable (p+35) :=
    header_addr lo limit fits 35 (by decide)
  have addr : (word (p+36+n)).toNat = p+36+n := value (by omega)
  have ok : w.heap.writable (p+36+n) := ⟨by omega,fits⟩
  have plus3 : word (n+2) + 3 = word (n+2+3) := plus _ 3
  have small : n+2 ≤ 65536 := by omega
  have big : n+2+3 ≤ 65536 := by omega
  air_step [trailer,writer31,List.drop_succ_cons,List.drop_zero,a,pc,offset,plus3,
    writable_store,addr,ok,low_field small,low_field big,high_field small,high_field big,
    h30.1,h30.2,h31.1,h31.2,h32.1,h32.2,h33.1,h33.2,h34.1,h34.2,h35.1,h35.2,
    result_length]
  exact ⟨_,rfl⟩

end ExpressionCompiler
