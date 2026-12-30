import ExpressionCompiler.Literal

namespace ExpressionCompiler
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase start assign finish Legal Protected Exit word base)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

structure Tagged (xs : Array UInt8) (r : Regs) (i d p tag : Nat) : Prop where
  keys : Keys xs r i d p
  code : r 18 = some (word tag)
  depth : d ≤ 4096
  width : tag < 256

theorem less {n m} (sn : n ≤ 65536) (sm : m ≤ 65536) (y z : Nat) :
    (if (if (word n).slt (word m) then (1 : Word) else 0) = 0 then z else y) =
      (if n < m then y else z) := by
  by_cases h : n < m
  · rw [lt sn sm h,if_pos h];simp
  rw [ge sn sm (by omega),if_neg h];rfl

theorem equal {n m} (sn : n ≤ 65536) (sm : m ≤ 65536) (y z : Nat) :
    (if (if word n = word m then (1 : Word) else 0) = 0 then z else y) =
      (if n = m then y else z) := by
  by_cases h : n = m
  · rw [if_pos (congrArg word h),if_pos h];simp
  rw [if_neg (different sn sm h),if_neg h];rfl

theorem Tagged.at5 {xs r i d p tag} (t : Tagged xs r i d p tag) (w : World) :
    ∃ r', tick writer true (live 5 r w) =
      live (if d = 0 then 15 else 16) r' w ∧ Tagged xs r' i d p tag := by
  have k := t.keys
  have small : d ≤ 65536 := Nat.le_trans t.depth (by decide)
  have br : (if (if word d = 0 then (1 : Word) else 0) = 0 then 16 else 15) =
      (if d = 0 then 15 else 16) := equal small (by decide : 0 ≤ 65536) _ _
  change ∃ r', unitStep _ true writer5 = _ ∧ _
  air_step [writer5,k.depth,br]
  exact ⟨_,rfl,⟨k.b,k.n,k.a,k.bad,k.pos,k.depth,k.pc⟩,t.code,t.depth,t.width⟩

theorem Tagged.at17 {xs r i d p tag} (t : Tagged xs r i d p tag) (w : World) :
    ∃ r', tick writer true (live 17 r w) =
      live (if tag < 3 then 18 else 19) r' w ∧ Tagged xs r' i d p tag := by
  have k := t.keys
  have small : tag ≤ 65536 := Nat.le_trans (Nat.le_of_lt t.width) (by decide)
  have br : (if (if (word tag).slt 3 then (1 : Word) else 0) = 0 then 19 else 18) =
      (if tag < 3 then 18 else 19) := less small (by decide : 3 ≤ 65536) _ _
  change ∃ r', unitStep _ true writer17 = _ ∧ _
  air_step [writer17,t.code,br]
  exact ⟨_,rfl,⟨k.b,k.n,k.a,k.bad,k.pos,k.depth,k.pc⟩,t.code,t.depth,t.width⟩

theorem Tagged.at19 {xs r i d p tag} (t : Tagged xs r i d p tag) (w : World) :
    ∃ r', tick writer true (live 19 r w) =
      live (if d < 2 then 23 else 24) r' w ∧ Tagged xs r' i d p tag := by
  have k := t.keys
  have small : d ≤ 65536 := Nat.le_trans t.depth (by decide)
  have br : (if (if (word d).slt 2 then (1 : Word) else 0) = 0 then 24 else 23) =
      (if d < 2 then 23 else 24) := less small (by decide : 2 ≤ 65536) _ _
  change ∃ r', unitStep _ true writer19 = _ ∧ _
  air_step [writer19,k.depth,br]
  exact ⟨_,rfl,⟨k.b,k.n,k.a,k.bad,k.pos,k.depth,k.pc⟩,t.code,t.depth,t.width⟩

theorem Tagged.at25 {xs r i d p tag} (t : Tagged xs r i d p tag) (w : World) :
    ∃ r', tick writer true (live 25 r w) =
      live (if tag < 6 then 26 else 27) r' w ∧ Tagged xs r' i d p tag := by
  have k := t.keys
  have small : tag ≤ 65536 := Nat.le_trans (Nat.le_of_lt t.width) (by decide)
  have br : (if (if (word tag).slt 6 then (1 : Word) else 0) = 0 then 27 else 26) =
      (if tag < 6 then 26 else 27) := less small (by decide : 6 ≤ 65536) _ _
  change ∃ r', unitStep _ true writer25 = _ ∧ _
  air_step [writer25,t.code,br]
  exact ⟨_,rfl,⟨k.b,k.n,k.a,k.bad,k.pos,k.depth,k.pc⟩,t.code,t.depth,t.width⟩

theorem Tagged.at27 {xs r i d p tag} (t : Tagged xs r i d p tag) (w : World) :
    ∃ r', tick writer true (live 27 r w) =
      live (if 8 < tag then 29 else 30) r' w ∧ Tagged xs r' i d p tag := by
  have k := t.keys
  have small : tag ≤ 65536 := Nat.le_trans (Nat.le_of_lt t.width) (by decide)
  have br : (if (if (8 : Word).slt (word tag) then (1 : Word) else 0) = 0 then 30 else 29) =
      (if 8 < tag then 29 else 30) := less (by decide : 8 ≤ 65536) small _ _
  change ∃ r', unitStep _ true writer27 = _ ∧ _
  air_step [writer27,t.code,br]
  exact ⟨_,rfl,⟨k.b,k.n,k.a,k.bad,k.pos,k.depth,k.pc⟩,t.code,t.depth,t.width⟩

end ExpressionCompiler
