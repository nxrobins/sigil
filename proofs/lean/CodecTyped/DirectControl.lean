import CodecTyped.Returns

namespace Codec.Typed.Direct
open Air
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem finishRet {t k n out r w e} :
    responds t k (.ret e) n out ⟨.live 0,r,w⟩ ↔
      r (e.place 0) = some n ∧ send w n = out := by
  simp only [responds,dispatch,finish]
  cases h : r (e.place 0) with
  | none =>
    simp only [fault,halted (by simp : ∀ i, Phase.fault ≠ .live i)]
    simp
  | some v =>
    rw [halted (by simp)]
    by_cases same : v = n <;> simp [same,send]

theorem selected {t k n out r w e y no} :
    Completed t k (choose ⟨.live 0,r,w⟩ e y no) n out ↔
      ∃ v, r (e.place 0) = some v ∧
        Completed t k ⟨if v = 0 then no else y,⟨.live 0,r,w⟩⟩ n out := by
  unfold choose
  cases h : r (e.place 0) with
  | none =>
    simp only [h,fault,halted (by simp : ∀ i, Phase.fault ≠ .live i)]
    simp
  | some v => simp [h]

theorem loopTest {t k n out r w e y no} :
    responds t k (.loop e y no) n out (eval t ⟨.live 0,r,w⟩ [.pay]) ↔
      w.credit > 0 ∧ Completed t k (choose ⟨.live 0,r,debit w⟩ e y no) n out := by
  by_cases h : w.credit = 0
  · simp only [responds,eval,List.foldl_cons,List.foldl_nil,perform,act,charge,h,↓reduceIte,
      dispatch,halted (by simp : ∀ i, Phase.exhausted ≠ .live i)]
    simp
  have pos : w.credit > 0 := by omega
  simp only [pos,true_and,responds,eval,List.foldl_cons,List.foldl_nil,perform,act,charge,
    if_neg h,dispatch,debit]

def Agrees (t : Tool) (n : Nat) (out : Store) (k : Nat) :=
  ∀ (c : Cursor) (env : Env) (w : Store) (r : Regs), named env r →
    (Completed t k ⟨c,⟨.live 0,r,w⟩⟩ n out ↔ Returns t n out k c env w)

theorem control_iff {t k n out r env} (w : Store) (ih : Agrees t n out k)
    (init : named env r) (z : Control) :
    responds t k z n out (eval t ⟨.live 0,r,w⟩ z.events) ↔
      Leaves t env w n out (fun d u => Returns t n out k d env u) z := by
  cases z with
  | jump c => exact ih c env w r init
  | invalid =>
    simp only [Control.events,eval,List.foldl_nil,responds,dispatch,fault,
      halted (by simp : ∀ i, Phase.fault ≠ .live i),Leaves]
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
    have mid : eval t ⟨.live 0,r,w⟩ (Control.loop e y no).events =
        eval t ⟨.live 0,s,u⟩ [.pay] := by
      simp only [Control.events,eval,List.foldl_append]
      unfold eval at eq
      rw [eq]
    rw [mid]
    exact loopTest.mpr ⟨budget,selected.mpr ⟨v,get,(ih _ _ _ _ (stable_name st init)).mpr last⟩⟩

end Codec.Typed.Direct
