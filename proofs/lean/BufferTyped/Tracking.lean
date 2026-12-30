import BufferTyped.Guards

namespace BufferTyped
open BufferCore

-- Track the same lexical context used to encode the current occurrence,
-- including the correct continuation after either arm of a branch.
def nextTrail (v : Env) : Cursor → Trail → Trail
  | .code (.stop _)::_, _::d => d
  | .code (.branch _ e _ _ k)::_, f::d =>
    refinePath f (decide (e.eval v ≠ 0)) e :: markRest k f d
  | .header e .. ::_, f::d => if e.eval v = 0 then f::d else f::f::d
  | _,d => d

theorem dispatch_tracks {c d} (ctx : Context c d (top d)) (u : Machine)
    (holds : Holds u.locals (top d)) :
    tracks (dispatch u (pending c).2) (nextTrail u.locals c d) := by
  rcases u with ⟨status,v,w⟩
  cases status with
  | live i =>
    cases ctx with
    | empty => simp [pending,dispatch,tracks]
    | @test c d f _ e b k _ body next rest =>
      simp only [dispatch,pending,nextTrail]
      by_cases low : w.fuel = 0
      · simp [low,tracks]
      · rw [if_neg low]
        split
        · exact pop_context (.code (List.Subset.refl _) next rest) holds
        · exact pop_context (.code (List.Subset.refl _) body
            (.test (List.Subset.refl _) body next rest)) holds
    | @code c d f _ b _ good rest =>
      cases b with
      | ret => simp [pending,dispatch,tracks]
      | stop => exact pop_context rest holds
      | loop a e b k =>
        simp only [safe,Bool.and_eq_true] at good
        exact pop_context (.test (List.Subset.refl _) good.1.2 good.2 rest) holds
      | branch a e y n k =>
        simp only [safe,Bool.and_eq_true] at good
        obtain ⟨⟨⟨⟨_,test⟩,yes⟩,no⟩,last⟩ := good
        have tail := resume_context rest last
        have more := guard_truth holds test
        simp only [pending,dispatch,nextTrail]
        by_cases isZero : e.eval v = 0
        · rw [if_pos isZero]
          simp only [isZero,ne_eq,not_true_eq_false,decide_false] at more ⊢
          exact pop_context (.code (List.Subset.refl _) no
            (widen tail (refine_more _ _ _))) more
        · rw [if_neg isZero]
          rw [decide_eq_true isZero] at more ⊢
          exact pop_context (.code (List.Subset.refl _) yes
            (widen tail (refine_more _ _ _))) more
  | _ => simp [dispatch,tracks]

def advanceTrail (u : Machine) (d : Trail) : Trail :=
  match u.status with
  | .live c => nextTrail ((pending c).1.foldl perform u).locals c d
  | _ => d

theorem tracking_step {u d} (ok : tracks u d) : tracks (tick u) (advanceTrail u d) := by
  cases h : u.status with
  | live c =>
    have ctx := (ok c h).1
    have after := clean_actions (current_clean ctx) u (ok c h).2
    simp only [tick,advanceTrail,h]
    exact dispatch_tracks ctx _ after
  | _ => simpa only [tick,advanceTrail,h] using ok

def paths (p : Body) (xs : Array UInt8) (b : Nat) : Nat → Trail
  | 0 => [[]]
  | k+1 => advanceTrail (execute p xs b k) (paths p xs b k)

theorem step_next (p : Body) (xs : Array UInt8) (b k : Nat) :
    execute p xs b (k+1) = tick (execute p xs b k) := by
  suffices ∀ u, walk (k+1) u = tick (walk k u) from this _
  induction k with
  | zero => intro; rfl
  | succ k ih => exact fun u => ih (tick u)

theorem path_invariant {p} (ok : safe [] p = true) (xs : Array UInt8) (b k : Nat) :
    tracks (execute p xs b k) (paths p xs b k) := by
  induction k with
  | zero =>
    exact pop_context (.code (List.Subset.refl _) ok (.empty [])) (by simp [Holds])
  | succ k ih => rw [step_next,paths]; exact tracking_step ih

/-- All active signed bounds hold before and after every typed action.
    This includes a condition evaluated after the last action. -/
theorem path_truth {p} (ok : safe [] p = true) (xs : Array UInt8) (b k n : Nat)
    (c : Cursor) (live : (execute p xs b k).status = .live c) :
    Holds (partialTick (execute p xs b k) n).locals (top (paths p xs b k)) :=
  current_truth (path_invariant ok xs b k) live n

end BufferTyped
