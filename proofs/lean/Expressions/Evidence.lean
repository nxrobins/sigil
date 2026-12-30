import Expressions.Reject
import Expressions.Rank
import Expressions.Agreement

namespace Expressions

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

namespace Air
open BufferCore (State Event Phase World Heap Regs start put Legal Protected
  invalid assign finish Coupled reduced strip Ty Exit Sections)

abbrev accepts (g : Guest) := matchesStages (reference g)

structure Verified (g : Guest) (a : Sections) : Prop where
  exactA0 : a.a0 = (reference g).words
  exactA1 : a.a1 = a.a0
  exactA2 : a.a2 = (reference g).meter.words
  typedSlots : (reference g).wf = true
  unchanged : ∀ other, a ≠ other → accepts g other = false
  simulated : ∀ s n, runAt (reference g).meter false n s = runAt (reference g) true n s
  legal : ∀ xs b n i, Legal xs b (point (reference g) (start xs b) n i).world
  secure : ∀ xs : Array UInt8, xs.size ≤ bound → ∀ b n i,
    Protected xs b (point (reference g) (start xs b) n i).world
  budgets : ∀ xs k b, b ≤ k → ∀ n i,
    Coupled (k-b) (point (reference g) (start xs k) n i) (point (reference g) (start xs b) n i)
  stop : ∀ xs b n, clock g b ≤ n → Ended (runAt (reference g).meter false n (start xs b))
  denied : ∀ xs : Array UInt8, xs.size ≤ bound → (begins g xs 0).phase = .refused ∧
    (begins g xs 0).world = (placed g xs 0).refuse ∧ readBack (begins g xs 0) = none
  paid : ∀ xs : Array UInt8, xs.size ≤ bound → ∀ b, ∃ r,
    begins g xs (b+1) = ⟨.live (route xs),r,(placed g xs (b+1)).pay⟩ ∧ Setup g xs r
  early : ∀ xs : Array UInt8, xs.size ≤ bound → invalidStart xs → ∀ b, ∃ n ≤ 5,
    readBack (runAt (reference g).meter false n (start xs (b+1))) = some (spec g xs)

theorem exact_stages {g s} (h : accepts g s = true) :
    s.a0 = (reference g).words ∧ s.a1 = s.a0 ∧ s.a2 = (reference g).meter.words :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp h).2

theorem invalidate {g a d} (ok : accepts g a = true) (change : a ≠ d) :
    accepts g d = false := by
  cases h : accepts g d with
  | false => rfl
  | true =>
    obtain ⟨x,y,z⟩ := exact_stages ok
    obtain ⟨l,m,n⟩ := exact_stages h
    cases a
    cases d
    simp_all

theorem sound {g a} (ok : accepts g a = true) : Verified g a := by
  obtain ⟨x,y,z⟩ := exact_stages ok
  refine ⟨x,y,z,well_formed _,fun _ => invalidate ok,meter_run _,all_cuts _,
    fun _ h b n i => BufferCore.protected_world h (all_cuts _ _ b n i),
    fun _ _ _ h n i => compare_credits _ _ h n i,bounded _,?_,
    fun _ h b => first_paid g h b,fun _ h he b => early_return g h he b⟩
  intro xs h
  obtain ⟨ph,w⟩ := first_denied g h
  exact ⟨ph,w,by simp [readBack,ph]⟩

end Air

end Expressions
