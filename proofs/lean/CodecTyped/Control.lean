import CodecTyped.Link

namespace Codec.Typed
open Air

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def Inferred (s : State) : Control → Prop
  | .branch e .. => ∀ i v, s.phase = .live i → s.regs (e.place 0) = some v → Holds s (learn v e)
  | _ => True

theorem inference (t : Tool) (s : State) (p : Script) :
    Inferred (eval t s p.events) p.exit := by
  unfold eval Script.events
  rw [List.foldl_append]
  cases p.exit with
  | branch e y n => exact fun _ _ live read => learned (t := t) (e := e) live read
  | _ => trivial

theorem positive {v : Nat} (nz : v ≠ 0) (e : Expr) : learn v e = learn 1 e := by
  unfold learn
  split <;> simp [gain,nz]

theorem dispatch_pair {l f z b fs u s}
    (ok : transfer l b fs f z = true) (rel : Pair b u s)
    (facts : Holds u fs) (fresh : Inferred u f) :
    Aligned l (dispatch u f) (finish s z) := by
  cases rel with
  | @dead ph v r w stop =>
    cases ph with
    | live i => exact False.elim (stop i rfl)
    | _ => exact .dead w (by simp)
  | @live v r i w slots =>
    cases f <;> cases z <;> simp only [transfer,Bool.and_eq_true,decide_eq_true_eq,
      Bool.false_eq_true] at ok
    case jump.jump => exact move slots facts ok
    case ret.ret =>
      rename_i e j
      simp only [dispatch,finish,slots _ _ ok]
      cases r j <;> exact .dead _ (by simp)
    case branch.branch =>
      rename_i e y n j a c merge
      obtain ⟨⟨read,yes⟩,no⟩ := ok
      have eq := slots _ _ read
      simp only [dispatch,choose,finish,eq]
      cases d : r j with
      | none => exact .dead _ (by simp)
      | some x =>
        have added := fresh 0 x rfl (eq.trans d)
        by_cases zero : x = 0
        · subst x
          simp only [↓reduceIte]
          exact move slots (merged facts added) no
        simp only [zero,↓reduceIte]
        rw [positive zero] at added
        exact move slots (merged facts added) yes
    case loop.loop =>
      rename_i e y n j a c
      obtain ⟨⟨read,yes⟩,no⟩ := ok
      simp only [dispatch,choose,finish,slots _ _ read]
      cases r j with
      | none => exact .dead _ (by simp)
      | some x =>
        by_cases zero : x = 0
        · simp only [zero,↓reduceIte]
          exact move slots facts no
        simp only [zero,↓reduceIte]
        exact move slots facts yes

end Codec.Typed
