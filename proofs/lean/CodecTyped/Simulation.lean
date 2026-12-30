import CodecTyped.Control

namespace Codec.Typed
open Air

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem nextStep {t l u s}
    (checkedCode : validates (program t) (entry t).meter l = true) (a : Aligned l u s) :
    Aligned l (tick t u) (step (real t) false (entry t).meter s) := by
  cases a with
  | @dead ph v r c w stop =>
    dsimp only [tick,eval]
    rw [inert stop]
    cases ph with
    | live i => exact False.elim (stop i rfl)
    | _ => exact .dead w (by simp)
  | @live p i v r w read slots facts =>
    obtain ⟨z,b,fetch,_,ok,ok'⟩ := linked checkedCode read
    have h := paired (target t) (.live (i := i) w slots) ok
    have sim := dispatch_pair ok' h (survives facts t _) (inference t _ _)
    rw [←same_helper t]
    simp only [tick,step,fetch,block]
    exact sim

theorem everyStep {t l u s}
    (chk : validates (program t) (entry t).meter l = true) (a : Aligned l u s) (k : Nat) :
    Aligned l (runFor t k u) (run (real t) false (entry t).meter k s) := by
  induction k generalizing u s with
  | zero => exact a
  | succ k ih => exact ih (nextStep chk a)

theorem everyCut {t l u s}
    (chk : validates (program t) (entry t).meter l = true) (a : Aligned l u s) (i : Nat) :
    ∃ b, Pair b (within t u i) (cut (real t) (entry t).meter s i) := by
  cases a with
  | @dead ph v r c w stop =>
    unfold within eval
    rw [inert stop]
    cases ph with
    | live j => exact False.elim (stop j rfl)
    | _ => exact ⟨[],.dead w (by simp)⟩
  | @live p j v r w read slots facts =>
    obtain ⟨z,b,fetch,_,ok,_⟩ := linked chk read
    rw [←same_helper t]
    simp only [within,cut,fetch]
    exact lineCut _ (.live w slots) ok i

theorem statementFacts {t l u s}
    (chk : validates (program t) (entry t).meter l = true) (a : Aligned l u s) :
    u.state.phase = .live 0 →
    Truth t u.state (pending u.cursor).actions (pending u.cursor).exit := by
  cases a with
  | dead _ stop => exact fun h => False.elim (stop 0 h)
  | live _ read _ facts =>
    obtain ⟨_,_,_,ok,_,_⟩ := linked chk read
    exact fun _ => valid_truth t facts ok

-- The observations include the full private store. The PC and the
-- remaining computation are represented by different types of cursor.
structure Same (u s : State) : Prop where
  world : u.world = s.world
  phase : u.phase = match s.phase with | .live _ => .live 0 | p => p
  result : readResult u = readResult s

theorem same {u s b} (h : Pair b u s) : Same u s := by
  cases h with
  | live => exact ⟨rfl,rfl,rfl⟩
  | @dead ph _ _ _ stop =>
    cases ph with
    | live i => exact False.elim (stop i rfl)
    | _ => exact ⟨rfl,rfl,rfl⟩

theorem pairs {l u s} (a : Aligned l u s) : Same u.state s := by
  cases a with
  | live w _ h _ => exact same (.live w h)
  | dead w stop => exact same (b := []) (.dead w stop)

structure Bridge (t : Tool) (l : Layout) : Prop where
  graph : validates (program t) (entry t).meter l = true
  calls : ∀ x, x < domain t → helperEval (program t) x = invoke (helper t) x
  steps : ∀ xs b k, Aligned l (execute t xs b k) (reached t xs b k)
  clauses : ∀ xs b k,
    let u := execute t xs b k
    u.state.phase = .live 0 → Truth t u.state (pending u.cursor).actions (pending u.cursor).exit
  cuts : ∀ xs b k i, Same (within t (execute t xs b k) i)
    (cut (real t) (entry t).meter (reached t xs b k) i)
  implicitSteps : ∀ xs b k,
    Same (execute t xs b k).state (run (spec t) true (entry t) k (begin xs b))

theorem bridge {t l} (chk : validates (program t) (entry t).meter l = true) : Bridge t l := by
  have steps : ∀ xs b k, Aligned l (execute t xs b k) (reached t xs b k) :=
    fun xs b k => everyStep chk (launch chk xs b) k
  refine ⟨chk,fun x h => (helper_result t x h).trans (summary_ok t x h).symm,steps,
    fun xs b k => statementFacts chk (steps xs b k),?_,?_⟩
  · intro xs b k i
    obtain ⟨_,h⟩ := everyCut chk (steps xs b k) i
    exact same h
  intro xs b k
  rw [←substitution]
  exact pairs (steps xs b k)

end Codec.Typed
