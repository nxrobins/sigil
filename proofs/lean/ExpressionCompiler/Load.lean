import ExpressionCompiler.Scan

namespace ExpressionCompiler
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase start assign finish Legal Protected Exit word base)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem enter_literal {xs r i d p} {w : World} (k : Keys xs r i d p)
    (small : xs.size ≤ 4096) (space : i+8 ≤ xs.size) :
    ∃ r', Path (live 4 r w) (live 9 r' w) ∧ Keys xs r' i d p ∧
      r' 26 = some 0 ∧ r' 27 = some (word (i+8)) := by
  have test := ge (by omega : xs.size ≤ 65536) (by omega) space
  have add : word i + 8 = word (i+8) := plus i 8
  suffices ∃ r', unitStep (live 4 r w) true writer4 = live 7 r' w ∧ Keys xs r' i d p by
    obtain ⟨r₁,e,v⟩ := this
    have u : Path (live 4 r w) (live 8 r₁ w) := Path.trans (.single e) (.single rfl)
    suffices ∃ t, unitStep (live 8 r₁ w) true writer8 = live 9 t w ∧ Keys xs t i d p ∧
        t 26 = some 0 ∧ t 27 = some (word (i+8)) by
      obtain ⟨t,f,rest⟩ := this
      exact ⟨t,u.trans (.single f),rest⟩
    air_step [writer8,v.pos,add]
    exact ⟨_,rfl,⟨v.b,v.n,v.a,v.bad,v.pos,v.depth,v.pc⟩,rfl,rfl⟩
  have test' : (word xs.size).slt (word (i+8)) = false := test
  have br : (if (if (word xs.size).slt (word (i+8)) then (1 : Word) else 0) = 0
      then 7 else 6) = 7 := by rw [test']; decide
  air_step [writer4,k.pos,k.n,add,br]
  exact ⟨_,rfl,k.b,k.n,k.a,k.bad,k.pos,k.depth,k.pc⟩

theorem load_test {xs r i d p j} {w : World} (k : Keys xs r i d p)
    (index : r 27 = some (word j)) (small : j ≤ 4096) (lo : i ≤ j)
    (pay : w.fuel ≠ 0) :
    ∃ r', tick writer true (live 9 r w) =
      live (if i < j then 10 else 11) r' w.pay ∧ Keys xs r' i d p ∧
      r' 26 = r 26 ∧ r' 27 = some (word j) := by
  have e : (if (if (word i).slt (word j) then (1 : Word) else 0) = 0
      then 11 else 10) = (if i < j then 10 else 11) := by
    by_cases l : i < j
    · rw [lt (by omega) (by omega) l,if_pos l];decide
    rw [ge (by omega) (by omega) (by omega),if_neg l];decide
  change ∃ r', unitStep _ true writer9 = _ ∧ _
  air_step [writer9,k.pos,index,if_neg pay,e]
  exact ⟨_,rfl,⟨k.b,k.n,k.a,k.bad,k.pos,k.depth,k.pc⟩,rfl,index⟩

theorem load_byte {xs r i d p j} {w : World} {a : Word} {v : Byte}
    (k : Keys xs r i d p) (index : r 27 = some (word (j+1)))
    (acc : r 26 = some a) (small : j+1 ≤ 4096)
    (mem : w.heap.read (base+j) = some (UInt8.ofBitVec v)) :
    ∃ r', tick writer true (live 10 r w) =
      live 9 r' (w.load (base+j) (UInt8.ofBitVec v)) ∧ Keys xs r' i d p ∧
      r' 26 = some (a * 256 + word v.toNat) ∧ r' 27 = some (word j) := by
  have addr : (word base + word j).toNat = base+j := by
    rw [plus,value (by unfold base;omega)]
  change ∃ r', unitStep _ true writer10 = _ ∧ _
  air_step [writer10,k.b,index,previous,acc,addr,mem]
  exact ⟨_,rfl,⟨k.b,k.n,k.a,k.bad,k.pos,k.depth,k.pc⟩,rfl,rfl⟩

end ExpressionCompiler
