import ExpressionTyped.Control

namespace ExpressionTyped
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase put finish Legal Protected Exit word base
  invalid assign Bin Sections)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem nextStep {t l u s}
    (checkedCode : validates (program t) (reference t) l = true) (a : Aligned l u s) :
    Aligned l (step u) (tick (reference t).meter false s) := by
  cases a with
  | @dead ph v r c w stop =>
    dsimp only [step,eval]
    rw [inert stop]
    cases ph with
    | live i => exact False.elim (stop i rfl)
    | _ => exact .dead w (by simp)
  | @live p i v r w read slots facts =>
    obtain ⟨z,b,fetch,_,ok,ok'⟩ := linked checkedCode read
    have h := paired (.live (i := i) w slots) ok
    have sim := dispatch_pair ok' h (survives facts _) (inference _ _)
    simp only [tick,step,Expressions.Air.Program.meter,List.getElem?_map,fetch,Option.map_some,unitStep]
    have fixed : z.meter.exit = z.exit := by cases z with | mk ops e => cases e <;> rfl
    rw [fixed]; exact sim

theorem everyStep {t l u s}
    (chk : validates (program t) (reference t) l = true) (a : Aligned l u s) (k : Nat) :
    Aligned l (runFor k u) (runAt (reference t).meter false k s) := by
  induction k generalizing u s with
  | zero => exact a
  | succ k ih => exact ih (nextStep chk a)

theorem everyCut {t l u s}
    (chk : validates (program t) (reference t) l = true) (a : Aligned l u s) (i : Nat) :
    ∃ b, Pair b (within u i) (atOp (reference t).meter s i) := by
  cases a with
  | @dead ph v r c w stop =>
    unfold within eval
    rw [inert stop]
    cases ph with
    | live j => exact False.elim (stop j rfl)
    | _ => exact ⟨[],.dead w (by simp)⟩
  | @live p j v r w read slots facts =>
    obtain ⟨z,b,fetch,_,ok,_⟩ := linked chk read
    simp only [within,atOp,Expressions.Air.Program.meter,List.getElem?_map,fetch,Option.map_some]
    exact lineCut (.live w slots) ok i

theorem statementFacts {t l u s}
    (chk : validates (program t) (reference t) l = true) (a : Aligned l u s) :
    u.state.phase = .live 0 →
    Truth u.state (pending u.cursor).actions (pending u.cursor).exit := by
  cases a with
  | dead _ stop => exact fun h => False.elim (stop 0 h)
  | live _ read _ facts =>
    obtain ⟨_,_,_,ok,_,_⟩ := linked chk read
    exact fun _ => valid_truth facts ok

-- The observations include the full private store. The PC and the
-- remaining computation are represented by different types of cursor.
structure Same (u s : State) : Prop where
  world : u.world = s.world
  phase : u.phase = match s.phase with | .live _ => .live 0 | p => p
  result : readBack u = readBack s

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

structure Bridge (t : Guest) (l : Layout) : Prop where
  graph : validates (program t) (reference t) l = true
  steps : ∀ xs b k, Aligned l (execute t xs b k) (trace t xs b k)
  clauses : ∀ xs b k,
    let u := execute t xs b k
    u.state.phase = .live 0 → Truth u.state (pending u.cursor).actions (pending u.cursor).exit
  cuts : ∀ xs b k i, Same (within (execute t xs b k) i)
    (atOp (reference t).meter (trace t xs b k) i)
  implicitSteps : ∀ xs b k,
    Same (execute t xs b k).state (runAt (reference t) true k (BufferCore.start xs b))

theorem bridge {t l} (chk : validates (program t) (reference t) l = true) : Bridge t l := by
  have steps : ∀ xs b k, Aligned l (execute t xs b k) (trace t xs b k) :=
    fun xs b k => everyStep chk (launch chk xs b) k
  refine ⟨chk,steps,
    fun xs b k => statementFacts chk (steps xs b k),?_,?_⟩
  · intro xs b k i
    obtain ⟨_,h⟩ := everyCut chk (steps xs b k) i
    exact same h
  intro xs b k
  rw [←meter_run]
  exact pairs (steps xs b k)

end ExpressionTyped
