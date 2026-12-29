import Expressions.Trials

namespace Expressions

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

namespace Air
open BufferCore (State Event Phase World Heap Regs start put Legal Protected
  invalid assign finish Coupled reduced strip Ty Exit Sections)

-- Validate the exact A0/A1/A2 projections for both guests before
-- reusing a row. The comparison applies to any proved row.
def agreesAt (readerImage writerImage : Sections) (r : Trial) :=
  accepts .interpreter readerImage && accepts .compiler writerImage && passes r

def sends (g : Guest) (xs : Array UInt8) (b : Nat) (ys : Bytes) :=
  ∃ i, readBack (trace g xs b i) = some ys

def delivered (r : Trial) (a b : Nat) (text raw : Bytes) :=
  sends .interpreter r.xs a text ∧ sends .compiler r.xs b raw

structure Pair (p q : Sections) (r : Trial) : Prop where
  left : Verified .interpreter p
  right : Verified .compiler q
  readerRun : Instance .interpreter r.xs r.a r.n
  writerRun : Instance .compiler r.xs r.b r.k
  both : ∀ a b text raw, delivered r a b text raw ↔
    r.a ≤ a ∧ r.b ≤ b ∧ text = interpret (bytes r.xs) ∧ raw = compile (bytes r.xs)
  agreement : ∀ a b text raw, delivered r a b text raw →
    Answer (bytes r.xs) text ∧
      ((¬WellFormed (bytes r.xs) ∧ text = bad ∧ raw = bad ∧ invoke raw = none) ∨
       ∃ t, source t = bytes r.xs ∧ raw = image (code t) ∧
         invoke raw = some t.value ∧ render t.value = some text ∧
         recover raw = some (bytes r.xs) ∧ raw.length ≤ 12309 ∧ (code t).length ≤ 8175)

theorem check_pair {p q r} (ok : agreesAt p q r = true) : Pair p q r := by
  obtain ⟨guests,good⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp guests
  obtain ⟨primary,secondary⟩ := Bool.and_eq_true_iff.mp good
  have x := confirmed primary
  have y := confirmed secondary
  have joint (a b text raw) : delivered r a b text raw ↔
      r.a ≤ a ∧ r.b ≤ b ∧ text = interpret (bytes r.xs) ∧ raw = compile (bytes r.xs) := by
    unfold delivered sends
    rw [x.visible,y.visible]
    exact ⟨fun h => ⟨h.1.1,h.2.1,h.1.2,h.2.2⟩, fun h => ⟨⟨h.1,h.2.2.1⟩,h.2.1,h.2.2.2⟩⟩
  refine ⟨sound left,sound right,x,y,joint,?_⟩
  intro a b text raw done
  obtain ⟨_,_,rfl,rfl⟩ := (joint ..).mp done
  refine ⟨(interprets ..).mp rfl,?_⟩
  have h : (bytes r.xs).length ≤ bound := by simpa [bytes] using x.inDomain
  rcases total h with bad|⟨t,src,lineEq,e,_,run,small,n,_⟩
  · exact .inl bad
  have limit : (source t).length ≤ bound := by rw [src]; exact h
  exact .inr ⟨t,src,e,run,(rendered _).trans (congrArg some lineEq.symm),
    by rw [e,recover_source limit,src],small,n⟩

theorem suite {p q} (left : accepts .interpreter p = true) (right : accepts .compiler q = true)
    (r : Trial) (mem : r ∈ casesToCheck) : Pair p q r :=
  check_pair (Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨left,right⟩,List.all_eq_true.mp passed r mem⟩)

end Air

end Expressions
