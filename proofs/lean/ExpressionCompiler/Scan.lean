import ExpressionCompiler.Bits

namespace ExpressionCompiler
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase start assign finish Legal Protected Exit word base)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

-- Reduce only the selected block. Leave heap operations and live
-- register values symbolic until their side conditions are discharged.
open Lean.Parser.Tactic in
macro "air_step" "[" ts:simpLemma,* "]" : tactic => `(tactic|
  simp only [unitStep, live, List.foldl_cons, List.foldl_nil, exec, charge,
    BufferCore.exec, finish, assign, readReg, extraValue, Extra.eval, BufferCore.Bin.eval,
    Option.bind_eq_bind, Option.bind_some, Nat.reduceEqDiff,↓reduceIte,
    $ts,*])

theorem Keys.loop {xs r i d p} {w : World} (k : Keys xs r i d p) (n : xs.size ≤ 4096)
    (hi : i ≤ xs.size) (pay : w.fuel ≠ 0) :
    ∃ r', tick writer true (live 1 r w) =
      live (if i < xs.size then 2 else 3) r' w.pay ∧ Keys xs r' i d p := by
  change ∃ r', unitStep _ true writer1 = _ ∧ _
  have e : (if (if (word i).slt (word xs.size) then (1 : Word) else 0) = 0
      then 3 else 2) = (if i < xs.size then 2 else 3) := by
    by_cases l : i < xs.size
    · rw [lt (by omega) (by omega) l, if_pos l]
      decide
    rw [ge (by omega) (by omega) (by omega), if_neg l]
    decide
  air_step [writer1,k.pos,k.n,if_neg pay,e]
  refine ⟨_,rfl,?_⟩
  exact ⟨k.b,k.n,k.a,k.bad,k.pos,k.depth,k.pc⟩

theorem Keys.tag {xs r i d p} {w : World} {ys x} (k : Keys xs r i d p)
    (z : Buffer xs w.heap ys) (get : (bytes xs)[i]? = some x) :
    ∃ r', tick writer true (live 2 r w) =
      live (if x.toNat = 0 then 4 else 5) r' (w.load (base+i) (UInt8.ofBitVec x)) ∧
      Keys xs r' (i+1) d p ∧ r' 18 = some (word x.toNat) := by
  have hi := (List.getElem?_eq_some_iff.mp get).choose
  have len := z.small
  simp only [bytes,List.length_map,Array.length_toList] at hi
  have addr : (word base + word i).toNat = base+i := by
    unfold bound at len
    rw [plus,value (by unfold base;omega)]
  have e : (if (if word (UInt8.ofBitVec x).toNat = 0 then (1 : Word) else 0) = 0
      then 5 else 4) = (if x.toNat = 0 then 4 else 5) := by
    change (if (if word x.toNat = word 0 then (1 : Word) else 0) = 0
      then 5 else 4) = _
    have := x.isLt
    by_cases h : x.toNat = 0
    · rw [if_pos (congrArg word h),if_pos h]
      decide
    rw [if_neg (different (by omega) (by decide) h),if_neg h]
    decide
  change ∃ r', unitStep _ true writer2 = _ ∧ _
  air_step [writer2,k.pos,k.b,addr,z.input i x get,e]
  refine ⟨_,rfl,⟨k.b,k.n,k.a,k.bad,?_,k.depth,k.pc⟩,rfl⟩
  exact congrArg some (plus i 1)

end ExpressionCompiler
