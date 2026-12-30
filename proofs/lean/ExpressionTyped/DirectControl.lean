import ExpressionTyped.Returns

namespace ExpressionTyped
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase put finish Legal Protected Exit word base
  invalid assign Bin Sections)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Direct

theorem finishRet {k n out r w e} :
    responds k (.ret e) n out ⟨.live 0,r,w⟩ ↔
      r (e.place 0) = some n ∧ send w n = out := by
  simp only [responds,dispatch,finish]
  cases h : r (e.place 0) with
  | none =>
    simp only [invalid,halted (by simp : ∀ i, Phase.invalid ≠ .live i)]
    simp
  | some v =>
    rw [halted (by simp)]
    by_cases same : v = n <;> simp [same,send]

theorem selected {k n out r w e y no} :
    Completed k (choose ⟨.live 0,r,w⟩ e y no) n out ↔
      ∃ v, r (e.place 0) = some v ∧
        Completed k ⟨if v = 0 then no else y,⟨.live 0,r,w⟩⟩ n out := by
  unfold choose
  cases h : r (e.place 0) with
  | none =>
    simp only [h,invalid,halted (by simp : ∀ i, Phase.invalid ≠ .live i)]
    simp
  | some v => simp [h]

theorem loopTest {k n out r w e y no} :
    responds k (.loop e y no) n out (eval ⟨.live 0,r,w⟩ [charge]) ↔
      w.fuel > 0 ∧ Completed k (choose ⟨.live 0,r,debit w⟩ e y no) n out := by
  by_cases h : w.fuel = 0
  · simp only [responds,eval,List.foldl_cons,List.foldl_nil,charge,exec,BufferCore.exec,h,↓reduceIte,
      dispatch,halted (by simp : ∀ i, Phase.refused ≠ .live i)]
    simp
  have pos : w.fuel > 0 := by omega
  simp only [pos,true_and,responds,eval,List.foldl_cons,List.foldl_nil,charge,exec,BufferCore.exec,
    if_neg h,dispatch,debit]

def Agrees (n : Word) (out : World) (k : Nat) :=
  ∀ (c : Cursor) (env : Env) (w : World) (r : Regs), named env r →
    (Completed k ⟨c,⟨.live 0,r,w⟩⟩ n out ↔ Returns n out k c env w)

theorem control_iff {k n out r env} (w : World) (ih : Agrees n out k)
    (init : named env r) (z : Control) :
    responds k z n out (eval ⟨.live 0,r,w⟩ z.events) ↔
      Leaves env w n out (fun d u => Returns n out k d env u) z := by
  cases z with
  | jump c => exact ih c env w r init
  | invalid =>
    simp only [Control.events,eval,List.foldl_nil,responds,dispatch,invalid,
      halted (by simp : ∀ i, Phase.invalid ≠ .live i),Leaves]
    simp
  | ret e =>
    constructor
    · intro h
      obtain ⟨s,u,eq,res⟩ := live_result h
      obtain ⟨get,ret⟩ := finishRet.mp res
      exact ⟨u,(expression_iff 0 init).mpr ⟨s,eq,get⟩,ret⟩
    rintro ⟨u,read,ret⟩
    obtain ⟨s,eq,get,_⟩ := run_expr read r 0 init
    rw [Control.events,eq]
    exact finishRet.mpr ⟨get,ret⟩
  | branch e y no =>
    constructor
    · intro h
      obtain ⟨s,u,eq,res⟩ := live_result h
      obtain ⟨v,get,last⟩ := selected.mp res
      obtain ⟨st,read⟩ := read_expr (d := 0) (e := e) init eq
      exact ⟨v,u,read.1 v get,(ih _ _ _ _ (stable_name st init)).mp last⟩
    rintro ⟨v,u,read,last⟩
    obtain ⟨s,eq,get,st⟩ := run_expr read r 0 init
    rw [Control.events,eq]
    exact selected.mpr ⟨v,get,(ih _ _ _ _ (stable_name st init)).mpr last⟩
  | loop e y no =>
    constructor
    · intro h
      obtain ⟨s,u,eq,res⟩ := live_result h
      rw [Control.events] at eq
      obtain ⟨r',w',first,second⟩ := intermediate eq
      rw [←second] at res
      obtain ⟨budget,chooseNext⟩ := loopTest.mp res
      obtain ⟨v,get,last⟩ := selected.mp chooseNext
      obtain ⟨st,read⟩ := read_expr (d := 0) (e := e) init first
      exact ⟨v,w',read.1 v get,budget,(ih _ _ _ _ (stable_name st init)).mp last⟩
    rintro ⟨v,u,read,budget,last⟩
    obtain ⟨s,eq,get,st⟩ := run_expr read r 0 init
    have mid : eval ⟨.live 0,r,w⟩ (Control.loop e y no).events =
        eval ⟨.live 0,s,u⟩ [charge] := by
      simp only [Control.events,eval,List.foldl_append]
      unfold eval at eq
      rw [eq]
    rw [mid]
    exact loopTest.mpr ⟨budget,selected.mpr ⟨v,get,(ih _ _ _ _ (stable_name st init)).mpr last⟩⟩

end Direct

end ExpressionTyped
