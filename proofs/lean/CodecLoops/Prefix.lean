import Codec.Evidence

namespace Codec.Loops
open Air

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

-- Every metered cut extends the same trace. A stopped state is absorbing.
def Closed (s : State) := ∀ i, s.phase ≠ .live i

structure Align (u v : State) : Prop where
  trace : ∃ d, v.world.log = d ++ u.world.log
  stopped : Closed u → v = u

theorem unchanged (s : State) : Align s s := ⟨⟨[],rfl⟩,fun _ => rfl⟩

theorem then_align {u v w : State} (h : Align u v) (k : Align v w) : Align u w := by
  constructor
  · obtain ⟨xs,hx⟩ := h.trace
    obtain ⟨ys,hy⟩ := k.trace
    exact ⟨ys++xs,by rw [hy,hx,List.append_assoc]⟩
  · intro stop
    rw [h.stopped stop] at k
    exact k.stopped stop

theorem traced {s v : State} {i : Nat} (live : s.phase = .live i)
     (h : v.world.log = s.world.log) : Align s v := ⟨⟨[],h⟩,fun c => False.elim (c i live)⟩
theorem logged {s v : State} {i : Nat} {e : Event} (live : s.phase = .live i)
     (h : v.world.log = e :: s.world.log) : Align s v :=
   ⟨⟨[e],h⟩,fun c => False.elim (c i live)⟩

theorem paid_one (s : State) : Align s (charge s) := by
  unfold charge
  split
  · rename_i i live
    split <;> exact logged live rfl
  exact unchanged _

theorem operation (call : Target) (s : State) (o : Op) :
     Align s (perform call false s o) := by
  change Align s (act call s o)
  unfold act
  split
  · rename_i i live
    repeat' first | exact paid_one _ | exact traced live rfl | exact logged live rfl | dsimp only | split
  exact unchanged _

theorem fold_align (call : Target) (s : State) (ops : List Op) :
     Align s (ops.foldl (perform call false) s) := by
  induction ops generalizing s with
  | nil => exact unchanged s
  | cons o ops ih => exact then_align (operation ..) (ih _)

theorem terminator (s : State) (e : Exit) : Align s (finish s e) := by
  unfold finish
  split
  · rename_i i live
    repeat' first | exact traced live rfl | exact logged live rfl | dsimp only | split
  exact unchanged _

theorem blockCut (call : Target) (p : Fn) (s : State) (i : Nat) :
     Align (cut call p s i) (step call false p s) := by
  unfold cut step
  cases live : s.phase with
  | live pc =>
    dsimp only
    cases found : p.blocks[pc]? with
    | some b =>
      apply then_align _ (terminator _ b.exit)
      have eq := List.foldl_append (l := b.ops.take i) (l' := b.ops.drop i) (f := perform call false) (b := s)
      rw [List.take_append_drop] at eq
      rw [eq]
      exact fold_align ..
    | none => exact traced live rfl
  | _ => exact unchanged _

theorem one (call : Target) (p : Fn) (s : State) : Align s (step call false p s) := by
  have h := blockCut call p s 0
  have z : cut call p s 0 = s := by
    unfold cut
    repeat' first | rfl | split
  rwa [z] at h

theorem runTrace (call : Target) (p : Fn) (k : Nat) (s : State) :
     Align s (run call false p k s) := by
  induction k generalizing s with
  | zero => exact unchanged _
  | succ n ih => exact then_align (one ..) (ih _)

theorem cut_aligned (t : Tool) (xs : Array Byte) (b k i n : Nat)
     (last : Closed (reached t xs b n)) :
     Align (cut (real t) (entry t).meter (reached t xs b k) i) (reached t xs b n) := by
  have extend (l h : Nat) : reached t xs b (l+h) =
        run (real t) false (entry t).meter h (reached t xs b l) := by
    unfold reached
    generalize begin xs b = s
    induction l generalizing s with
    | zero => simp [run]
    | succ j ih => rw [Nat.succ_add]; simp only [run]; exact ih _
  by_cases lt : k < n
  · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ n from lt)
    rw [hj,extend,extend k 1,run,run]
    exact then_align (blockCut ..) (runTrace ..)
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt lt)
  rw [hj,extend,(runTrace _ _ _ _).stopped last]
  have no : cut (real t) (entry t).meter (reached t xs b n) i = reached t xs b n := by
    unfold cut
    split
    · exact False.elim (last _ ‹_›)
    rfl
  rw [no]
  exact unchanged _

theorem never_failed {t : Tool} {xs : Array Byte} {b n : Nat}
     (last : (∃ v, (reached t xs b n).phase = .done v) ∨ (reached t xs b n).phase = .exhausted)
     (k i : Nat) :
     let u := cut (real t) (entry t).meter (reached t xs b k) i
     u.phase ≠ .fault ∧ u.phase ≠ .noSpace ∧
       (∀ ys, readResult u = some ys → readResult (reached t xs b n) = some ys) ∧
       ∃ d, (reached t xs b n).world.log = d ++ u.world.log := by
  let u := cut (real t) (entry t).meter (reached t xs b k) i
  have h := cut_aligned t xs b k i n (by
    intro pc
    rcases last with ⟨v,h⟩|h <;> rw [h] <;> simp)
  refine ⟨fun bad => ?_,fun bad => ?_,?_,h.trace⟩
  · rw [h.stopped (by intro pc; rw [bad]; simp)] at last
    simp [bad] at last
  · rw [h.stopped (by intro pc; rw [bad]; simp)] at last
    simp [bad] at last
  · change ∀ ys, readResult u = some ys → _
    intro ys exposed
    have cl : Closed u := by
      intro pc live
      simp [readResult,live] at exposed
    rw [h.stopped cl]
    exact exposed

end Codec.Loops
