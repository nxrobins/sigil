import ExpressionTyped.DirectRun
import ExpressionTyped.Layouts

namespace ExpressionTyped
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase put finish Legal Protected Exit word base
  invalid assign Bin Sections)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Direct

def Declares (env : Env) (fs : Facts) : Prop :=
  ∀ p ∈ fs, ∃ v, env p.1 = some v ∧ satisfies v p.2 = true

inductive ValidSequence (ctl : Control) :
    Env → World → List Action → Env → World → Prop where
  | done {env w} : Declares env ctl.needs → ValidSequence ctl env w [] env w
  | next {env w f u g v} {a : Action} {l} :
      Declares env a.needs → Apply env w a f u →
      ValidSequence ctl f u l g v → ValidSequence ctl env w (a::l) g v

theorem localFacts {env r w fs} (init : named env r) (h : Holds ⟨.live 0,r,w⟩ fs) :
    Declares env fs := by
  intro p hp
  obtain ⟨v,val,ok⟩ := h 0 rfl p hp
  exact ⟨v,(init _).symm.trans val,ok⟩

theorem valid_sequence {env r w xs f u ctl} (init : named env r)
    (h : Sequence env w xs f u) (truth : Truth ⟨.live 0,r,w⟩ xs ctl) :
    ValidSequence ctl env w xs f u := by
  induction h generalizing r with
  | nil => exact .done (localFacts init truth)
  | cons a _ ih =>
    obtain ⟨s,go,h'⟩ := run_action init a
    rw [Truth,go] at truth
    exact .next (localFacts init truth.1) a (ih h' truth.2)

-- Strengthen the success derivation by checking action and control
-- claims under the lexical environment, before each update.
def Certified (n : Word) (out : World) : Nat → Cursor → Env → World → Prop
  | 0,_,_,_ => False
  | k+1,c,env,w =>
    let p := pending c
    ∃ f u, ValidSequence p.exit env w p.actions f u ∧
      Leaves f u n out (fun d v => Certified n out k d f v) p.exit

theorem certified {t n out k c env w r s}
    (aligned : Aligned (layout t) ⟨c,⟨.live 0,r,w⟩⟩ s)
    (init : named env r) (h : Returns n out k c env w) :
    Certified n out k c env w := by
  induction k generalizing c env w r s with
  | zero => exact h
  | succ k ih =>
    rw [Returns] at h
    rw [Certified]
    obtain ⟨f,u,seq,last⟩ := h
    have chk := graph t
    have clauses := statementFacts chk aligned rfl
    have next := nextStep chk aligned
    obtain ⟨q,done,fits⟩ := run_sequence init seq
    refine ⟨f,u,valid_sequence init seq clauses,?_⟩
    simp only [step,Script.events,eval,List.foldl_append] at next
    unfold eval at done
    rw [done] at next
    generalize (pending c).exit = z at next last ⊢
    cases z with
    | invalid => exact last
    | ret e => exact last
    | jump d => exact ih next fits last
    | branch e y no =>
      obtain ⟨v,j,h,tail⟩ := last
      refine ⟨v,j,h,?_⟩
      obtain ⟨a,go,get,stable⟩ := run_expr h q 0 fits
      unfold eval at go
      simp only [Control.events,go,dispatch,choose,get] at next
      exact ih next (stable_name stable fits) tail
    | loop e y no =>
      obtain ⟨v,j,h,fee,tail⟩ := last
      refine ⟨v,j,h,fee,?_⟩
      obtain ⟨a,go,get,stable⟩ := run_expr h q 0 fits
      unfold eval at go
      simp only [Control.events,List.foldl_append,go,List.foldl_cons,List.foldl_nil,
        exec,BufferCore.exec,charge,Nat.ne_of_gt fee,↓reduceIte,dispatch,choose,get] at next
      exact ih next (stable_name stable fits) tail

theorem checked_result {t xs b k n out} (h : resultAt t xs b k n out) :
    wellFormed (program t) = true ∧
    Certified n out k [.code (program t).main] (initialEnv xs) (.start xs b) := by
  have startOK := launch (graph t) xs b
  exact ⟨scope t,certified startOK (by intro x; cases x <;> rfl) h⟩

theorem forgetFacts {n out k c env w} (h : Certified n out k c env w) :
    Returns n out k c env w := by
  induction k generalizing c env w with
  | zero => exact h
  | succ k ih =>
    rw [Certified] at h
    rw [Returns]
    obtain ⟨f,u,seq,last⟩ := h
    have erase : ∀ {a e r g v z}, ValidSequence z e r a g v → Sequence e r a g v := by
      intro a e r g v z valid
      induction valid with
      | done => exact .nil
      | next _ h _ step => exact .cons h step
    refine ⟨f,u,erase seq,?_⟩
    generalize (pending c).exit = z at last ⊢
    cases z with
    | ret | invalid => exact last
    | jump => exact ih last
    | branch =>
      obtain ⟨v,j,h,tail⟩ := last
      exact ⟨v,j,h,ih tail⟩
    | loop =>
      obtain ⟨v,j,h,pay,tail⟩ := last
      exact ⟨v,j,h,pay,ih tail⟩

def checkedAt (t : Guest) (xs : Array UInt8) (b k : Nat) (n : Word) (out : World) :=
  wellFormed (program t) = true ∧
    Certified n out k [.code (program t).main] (initialEnv xs) (.start xs b)

theorem checked_iff (t xs b k n out) :
    checkedAt t xs b k n out ↔ resultAt t xs b k n out :=
  ⟨fun h => forgetFacts h.2,checked_result⟩

end Direct

end ExpressionTyped
