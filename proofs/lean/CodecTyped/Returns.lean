import CodecTyped.DirectActions
import CodecTyped.Rename

namespace Codec.Typed.Direct
open Air
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def Completed (t : Tool) (k : Nat) (m : Machine) (n : Nat) (out : Store) : Prop :=
  let s := (runFor t k m).state
  s.phase = .done n ∧ s.world = out

theorem halted {t k p r w c n out} (stop : ∀ i, p ≠ Phase.live i) :
    Completed t k ⟨c,⟨p,r,w⟩⟩ n out ↔ p = .done n ∧ w = out := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    unfold Completed
    simp only [runFor,tick,eval,inert stop]
    cases p with
    | live i => exact False.elim (stop i rfl)
    | _ => exact ih

def responds (t : Tool) (k : Nat) (z : Control) (n : Nat) (out : Store) (s : State) :=
  Completed t k (dispatch s z) n out

theorem needsLive {t k z n out p r w}
    (h : responds t k z n out ⟨p,r,w⟩) (possible : p = .live 0 ∨ p = .exhausted ∨
      p = .fault ∨ p = .noSpace) : p = .live 0 := by
  rcases possible with rfl|rfl|rfl|rfl
  · rfl
  all_goals
    simp only [responds,dispatch] at h
    exact False.elim (by have := (halted (by simp)).mp h; simp at this)

def Open (s : State) :=
  s.phase = .live 0 ∨ s.phase = .exhausted ∨ s.phase = .fault ∨ s.phase = .noSpace

theorem remains {s : State} (h : Open s) (t : Tool) (l : List Op) : Open (eval t s l) := by
  induction l generalizing s with
  | nil => exact h
  | cons a l ih =>
    apply ih (s := perform (target t) false s a)
    rcases s with ⟨p,r,w⟩
    change p = .live 0 ∨ p = .exhausted ∨ p = .fault ∨ p = .noSpace at h
    rcases h with rfl|rfl|rfl|rfl
    · cases a <;> simp only [Open,perform,act,charge]
      all_goals repeat' first | (solve | simp [fault]) | split
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    exact .inr (.inr (.inr rfl))

theorem live_result {t k z n out r w ops}
    (h : responds t k z n out (eval t ⟨.live 0,r,w⟩ ops)) :
    ∃ s u, eval t ⟨.live 0,r,w⟩ ops = ⟨.live 0,s,u⟩ ∧
      responds t k z n out ⟨.live 0,s,u⟩ := by
  have ok := remains (s := ⟨.live 0,r,w⟩) (.inl rfl) t ops
  generalize eval t ⟨.live 0,r,w⟩ ops = final at h ok
  obtain ⟨p,s,u⟩ := final
  have live := needsLive h ok
  subst p
  exact ⟨_,_,rfl,h⟩

def send (w : Store) (n : Nat) := {w with log := Event.returned n :: w.log}
def debit (w : Store) := {w with credit := w.credit-1,log := Event.debit :: w.log}

-- Successful control transfer expressed directly on the lexical
-- environment. The continuation consumes one smaller block bound.
def Leaves (t : Tool) (env : Env) (w : Store) (n : Nat) (out : Store)
    (more : Cursor → Store → Prop) : Control → Prop
  | .jump c => more c w
  | .ret e => ∃ u, Read t env w e n u ∧ send u n = out
  | .branch e y no => ∃ v u, Read t env w e v u ∧ more (if v = 0 then no else y) u
  | .loop e y no => ∃ v u, Read t env w e v u ∧ u.credit > 0 ∧
      more (if v = 0 then no else y) (debit u)
  | .invalid => False

def Returns (t : Tool) (n : Nat) (out : Store) : Nat → Cursor → Env → Store → Prop
  | 0,_,_,_ => False
  | k+1,c,env,w =>
    let p := pending c
    ∃ f u, Sequence t env w p.actions f u ∧
      Leaves t f u n out (fun d v => Returns t n out k d f v) p.exit

end Codec.Typed.Direct
