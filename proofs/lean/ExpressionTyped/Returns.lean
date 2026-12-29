import ExpressionTyped.DirectActions

namespace ExpressionTyped
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase put finish Legal Protected Exit word base
  invalid assign Bin Sections)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Direct

def Completed (k : Nat) (m : Machine) (n : Word) (out : World) : Prop :=
  let s := (runFor k m).state
  s.phase = .done n ∧ s.world = out

theorem halted {k p r w c n out} (stop : ∀ i, p ≠ Phase.live i) :
    Completed k ⟨c,⟨p,r,w⟩⟩ n out ↔ p = .done n ∧ w = out := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    unfold Completed
    simp only [runFor,step,eval,inert stop]
    cases p with
    | live i => exact False.elim (stop i rfl)
    | _ => exact ih

def responds (k : Nat) (z : Control) (n : Word) (out : World) (s : State) :=
  Completed k (dispatch s z) n out

theorem needsLive {k z n out p r w}
    (h : responds k z n out ⟨p,r,w⟩) (possible : p = .live 0 ∨ p = .refused ∨
      p = .invalid ∨ p = .noSpace) : p = .live 0 := by
  rcases possible with rfl|rfl|rfl|rfl
  · rfl
  all_goals
    simp only [responds,dispatch] at h
    exact False.elim (by have := (halted (by simp)).mp h; simp at this)

def Open (s : State) :=
  s.phase = .live 0 ∨ s.phase = .refused ∨ s.phase = .invalid ∨ s.phase = .noSpace

theorem remains {s : State} (h : Open s) (l : List Op) : Open (eval s l) := by
  induction l generalizing s with
  | nil => exact h
  | cons a l ih =>
    apply ih (s := exec s a)
    rcases s with ⟨p,r,w⟩
    change p = .live 0 ∨ p = .refused ∨ p = .invalid ∨ p = .noSpace at h
    rcases h with rfl|rfl|rfl|rfl
    · cases a with
      | base o =>
        cases o <;> simp only [Open,exec,BufferCore.exec]
        all_goals repeat' first | (solve | simp [invalid,assign]) | split
      | extra =>
        simp only [Open,exec]
        split <;> simp [assign,invalid]
    all_goals rw [still (by simp)];simp [Open]

theorem live_result {k z n out r w ops}
    (h : responds k z n out (eval ⟨.live 0,r,w⟩ ops)) :
    ∃ s u, eval ⟨.live 0,r,w⟩ ops = ⟨.live 0,s,u⟩ ∧
      responds k z n out ⟨.live 0,s,u⟩ := by
  have ok := remains (s := ⟨.live 0,r,w⟩) (.inl rfl) ops
  generalize eval ⟨.live 0,r,w⟩ ops = final at h ok
  obtain ⟨p,s,u⟩ := final
  have live := needsLive h ok
  subst p
  exact ⟨_,_,rfl,h⟩

def send (w : World) (n : Word) := w.send n
def debit (w : World) := w.pay

-- Successful control transfer expressed directly on the lexical
-- environment. The continuation consumes one smaller block bound.
def Leaves (env : Env) (w : World) (n : Word) (out : World)
    (more : Cursor → World → Prop) : Control → Prop
  | .jump c => more c w
  | .ret e => ∃ u, Read env w e n u ∧ send u n = out
  | .branch e y no => ∃ v u, Read env w e v u ∧ more (if v = 0 then no else y) u
  | .loop e y no => ∃ v u, Read env w e v u ∧ u.fuel > 0 ∧
      more (if v = 0 then no else y) (debit u)
  | .invalid => False

def Returns (n : Word) (out : World) : Nat → Cursor → Env → World → Prop
  | 0,_,_,_ => False
  | k+1,c,env,w =>
    let p := pending c
    ∃ f u, Sequence env w p.actions f u ∧
      Leaves f u n out (fun d v => Returns n out k d f v) p.exit

end Direct

end ExpressionTyped
