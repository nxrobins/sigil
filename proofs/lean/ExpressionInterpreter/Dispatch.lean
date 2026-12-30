import ExpressionInterpreter.Operands

namespace ExpressionInterpreter
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase start assign finish Legal Protected Exit word base)
open ExpressionCompiler (region region_append region_preserve region_write extract live
  finishWord value lt ge plus previous less equal collect collected_literal fromRight
  shr BadHead classify broken step_drop next_token no_fault denied_heap replayHeap)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

structure Args (xs : Array UInt8) (r : Regs) (i p tag : Nat) (x y : Word) : Prop where
  keys : Keys xs r i p
  code : r 16 = some (word tag)
  hi : tag ≤ 65536
  right : r 33 = some y
  left : r 47 = some x

theorem Args.at26 {xs r i p tag x y} (a : Args xs r i p tag x y) (w : World) :
    ∃ u, Path (live 26 r w) (live (if tag = 3 then 27 else 28) u w) ∧
      Args xs u i p tag x y := by
  have k := a.keys
  have br : (if (if word tag = 3 then (1 : Word) else 0) = 0 then 28 else 27) =
      (if tag = 3 then 27 else 28) := equal a.hi (by decide : 3 ≤ 65536) _ _
  suffices h : ∃ u, unitStep (live 26 r w) true reader26 =
      live (if tag = 3 then 27 else 28) u w ∧ Args xs u i p tag x y from
    h.imp fun _ e => ⟨.single e.1,e.2⟩
  air_step [reader26,a.code,br]
  exact ⟨_,rfl,⟨k.b,k.n,k.a,k.bad,k.lo,k.sp,k.pos⟩,a.code,a.hi,a.right,a.left⟩

theorem Args.at28 {xs r i p tag x y} (a : Args xs r i p tag x y) (w : World) :
    ∃ u, Path (live 28 r w) (live (if tag = 4 then 29 else 30) u w) ∧
      Args xs u i p tag x y := by
  have k := a.keys
  have br : (if (if word tag = 4 then (1 : Word) else 0) = 0 then 30 else 29) =
      (if tag = 4 then 29 else 30) := equal a.hi (by decide : 4 ≤ 65536) _ _
  suffices h : ∃ u, unitStep (live 28 r w) true reader28 =
      live (if tag = 4 then 29 else 30) u w ∧ Args xs u i p tag x y from
    h.imp fun _ e => ⟨.single e.1,e.2⟩
  air_step [reader28,a.code,br]
  exact ⟨_,rfl,⟨k.b,k.n,k.a,k.bad,k.lo,k.sp,k.pos⟩,a.code,a.hi,a.right,a.left⟩

theorem Args.at30 {xs r i p tag x y} (a : Args xs r i p tag x y) (w : World) :
    ∃ u, Path (live 30 r w) (live (if tag = 5 then 31 else 32) u w) ∧
      Args xs u i p tag x y := by
  have k := a.keys
  have br : (if (if word tag = 5 then (1 : Word) else 0) = 0 then 32 else 31) =
      (if tag = 5 then 31 else 32) := equal a.hi (by decide : 5 ≤ 65536) _ _
  suffices h : ∃ u, unitStep (live 30 r w) true reader30 =
      live (if tag = 5 then 31 else 32) u w ∧ Args xs u i p tag x y from
    h.imp fun _ e => ⟨.single e.1,e.2⟩
  air_step [reader30,a.code,br]
  exact ⟨_,rfl,⟨k.b,k.n,k.a,k.bad,k.lo,k.sp,k.pos⟩,a.code,a.hi,a.right,a.left⟩

theorem Args.at32 {xs r i p tag x y} (a : Args xs r i p tag x y) (w : World) :
    ∃ u, Path (live 32 r w) (live (if tag = 6 then 33 else 34) u w) ∧
      Args xs u i p tag x y := by
  have k := a.keys
  have br : (if (if word tag = 6 then (1 : Word) else 0) = 0 then 34 else 33) =
      (if tag = 6 then 33 else 34) := equal a.hi (by decide : 6 ≤ 65536) _ _
  suffices h : ∃ u, unitStep (live 32 r w) true reader32 =
      live (if tag = 6 then 33 else 34) u w ∧ Args xs u i p tag x y from
    h.imp fun _ e => ⟨.single e.1,e.2⟩
  air_step [reader32,a.code,br]
  exact ⟨_,rfl,⟨k.b,k.n,k.a,k.bad,k.lo,k.sp,k.pos⟩,a.code,a.hi,a.right,a.left⟩

theorem Args.at34 {xs r i p tag x y} (a : Args xs r i p tag x y) (w : World) :
    ∃ u, Path (live 34 r w) (live (if tag = 7 then 35 else 36) u w) ∧
      Args xs u i p tag x y := by
  have k := a.keys
  have br : (if (if word tag = 7 then (1 : Word) else 0) = 0 then 36 else 35) =
      (if tag = 7 then 35 else 36) := equal a.hi (by decide : 7 ≤ 65536) _ _
  suffices h : ∃ u, unitStep (live 34 r w) true reader34 =
      live (if tag = 7 then 35 else 36) u w ∧ Args xs u i p tag x y from
    h.imp fun _ e => ⟨.single e.1,e.2⟩
  air_step [reader34,a.code,br]
  exact ⟨_,rfl,⟨k.b,k.n,k.a,k.bad,k.lo,k.sp,k.pos⟩,a.code,a.hi,a.right,a.left⟩

theorem Args.at36 {xs r i p tag x y} (a : Args xs r i p tag x y) (w : World) :
    ∃ u, Path (live 36 r w) (live (if tag = 8 then 37 else 38) u w) ∧
      Args xs u i p tag x y := by
  have k := a.keys
  have br : (if (if word tag = 8 then (1 : Word) else 0) = 0 then 38 else 37) =
      (if tag = 8 then 37 else 38) := equal a.hi (by decide : 8 ≤ 65536) _ _
  suffices h : ∃ u, unitStep (live 36 r w) true reader36 =
      live (if tag = 8 then 37 else 38) u w ∧ Args xs u i p tag x y from
    h.imp fun _ e => ⟨.single e.1,e.2⟩
  air_step [reader36,a.code,br]
  exact ⟨_,rfl,⟨k.b,k.n,k.a,k.bad,k.lo,k.sp,k.pos⟩,a.code,a.hi,a.right,a.left⟩

def route (tag : Nat) :=
  if tag = 3 then 27 else
  if tag = 4 then 29 else
  if tag = 5 then 31 else
  if tag = 6 then 33 else
  if tag = 7 then 35 else
  if tag = 8 then 37 else 38

theorem branch {xs r i p tag x y} (a : Args xs r i p tag x y) (w : World) :
    ∃ u, Path (live 26 r w) (live (route tag) u w) ∧ Args xs u i p tag x y := by
  unfold route
  have path := Path.refl (live 26 r w)
  obtain ⟨_,e,a⟩ := a.at26 w
  by_cases h : tag = 3
  · rw [if_pos h] at e ⊢
    exact ⟨_,path.trans e,a⟩
  rw [if_neg h] at e ⊢
  have path := path.trans e
  obtain ⟨_,e,a⟩ := a.at28 w
  by_cases h : tag = 4
  · rw [if_pos h] at e ⊢
    exact ⟨_,path.trans e,a⟩
  rw [if_neg h] at e ⊢
  have path := path.trans e
  obtain ⟨_,e,a⟩ := a.at30 w
  by_cases h : tag = 5
  · rw [if_pos h] at e ⊢
    exact ⟨_,path.trans e,a⟩
  rw [if_neg h] at e ⊢
  have path := path.trans e
  obtain ⟨_,e,a⟩ := a.at32 w
  by_cases h : tag = 6
  · rw [if_pos h] at e ⊢
    exact ⟨_,path.trans e,a⟩
  rw [if_neg h] at e ⊢
  have path := path.trans e
  obtain ⟨_,e,a⟩ := a.at34 w
  by_cases h : tag = 7
  · rw [if_pos h] at e ⊢
    exact ⟨_,path.trans e,a⟩
  rw [if_neg h] at e ⊢
  have path := path.trans e
  obtain ⟨_,e,a⟩ := a.at36 w
  by_cases h : tag = 8
  · rw [if_pos h] at e ⊢
    exact ⟨_,path.trans e,a⟩
  rw [if_neg h] at e ⊢
  have path := path.trans e
  exact ⟨_,path,a⟩

end ExpressionInterpreter
