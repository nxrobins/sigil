import Functional.Wasm.Joint

/- Synchronize an additional history with one already-ordered execution
   of the five lower machines. The extra history can wait on a pending
   host response. No completed payment or refusal is hidden. -/
namespace TypedCore.Loop
open Functional Wasm.Schedule

/-- Index i in the extra history and index j in the existing path.
    The proof constructs the whole path, never restarting at a prefix. -/
inductive Paired (f g : History) : Nat → Nat → Prop where
  | start : f 0 = g 0 → Paired f g 0 0
  | push {i j k l : Nat} : Paired f g i j → Tick i k → Tick j l →
      i+j < k+l → f k = g l → Paired f g k l

def CoveredPair (f g : History) (m n : Nat) : Prop :=
  Paired f g m n ∧
  (∀ i ≤ m, ∃ j ≤ n, f i = g j) ∧
  (∀ j ≤ n, ∃ i ≤ m, f i = g j)

theorem coverage {f g : History} {m n : Nat} (pair : Paired f g m n) :
    CoveredPair f g m n := by
  refine ⟨pair,?_⟩
  induction pair with
  | start eq => simp [eq]
  | @push i j k l _ left right _ eq ih =>
    rcases left with ⟨la,lb⟩
    rcases right with ⟨ra,rb⟩
    constructor
    · intro a ha
      by_cases h : a = k
      · exact ⟨l,by omega,h ▸ eq⟩
      obtain ⟨b,hb,e⟩ := ih.1 a (by omega)
      exact ⟨b,by omega,e⟩
    · intro b hb
      by_cases h : b = l
      · exact ⟨k,by omega,h ▸ eq⟩
      obtain ⟨a,ha,e⟩ := ih.2 b (by omega)
      exact ⟨a,by omega,e⟩

/-- Work backwards. When neither machine can take a silent predecessor,
    the previous distinct notice fixes both incoming observations. -/
theorem pair {f g : History} {b : Nat} (hf : Steps f b) (hg : Steps g b)
    (m n : Nat) (eq : f m = g n) : Paired f g m n := by
  by_cases z : m + n = 0
  · obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp z
    exact .start eq
  by_cases a : 0 < m ∧ f (m-1) = f m
  · exact .push (pair hf hg (m-1) n (a.2.trans eq)) (by unfold Tick; omega)
      (by unfold Tick; omega) (by omega) eq
  by_cases d : 0 < n ∧ g (n-1) = g n
  · exact .push (pair hf hg m (n-1) (eq.trans d.2.symm)) (by unfold Tick; omega)
      (by unfold Tick; omega) (by omega) eq
  have both : f (m-1) = g (n-1) := by rw [previous hf a, previous hg d, eq]
  exact .push (pair hf hg (m-1) (n-1) both) (by unfold Tick; omega)
    (by unfold Tick; omega) (by omega) eq
termination_by m + n

open Wasm.Spec.Context

def along (a : History) (path : Nat → Point) (length : Nat) : History :=
  fun i => a (path (min i length)).1.a

theorem along_steps {a : History} {b length : Nat} {path : Nat → Point}
    (ha : Steps a b) (hz : path 0 = (zeroTime,0))
    (moves : ∀ i < length, advances (path i) (path (i+1))) :
    Steps (along a path length) b := by
  refine ⟨by simp [along,hz,zeroTime,ha.1],?_⟩
  intro i
  unfold along
  by_cases h : i < length
  · rw [Nat.min_eq_left (by omega),Nat.min_eq_left h]
    have step := axes Clocks.a (fun _ _ m => m.1) _ _ (moves i h)
    unfold Tick at step
    by_cases same : (path (i+1)).1.a = (path i).1.a
    · rw [same]; exact .inl rfl
    rw [show (path (i+1)).1.a = (path i).1.a + 1 by omega]
    exact ha.2 _
  · simp only [Nat.min_eq_right (show length ≤ i by omega),
      Nat.min_eq_right (show length ≤ i+1 by omega)]
    exact .inl rfl

/-- One path visits every AIR, metered, Wasm, focused and nested prefix.
    The paired path visits every point of this very path and every typed
    prefix. Its length is bounded by the sum of the six clocks. -/
def Six (f a : History) (P : Clocks → Nat → Prop) (k : Nat) (t : Clocks) (j : Nat) : Prop :=
  ∃ last ≤ t.sum + j, ∃ path : Nat → Point,
    path 0 = (zeroTime,0) ∧ path last = (t,j) ∧
    (∀ i < last, advances (path i) (path (i+1))) ∧
    (∀ i ≤ last, P (path i).1 (path i).2) ∧
    (∀ i ≤ t.a, ∃ u ≤ last, (path u).1.a = i) ∧
    (∀ i ≤ t.m, ∃ u ≤ last, (path u).1.m = i) ∧
    (∀ i ≤ t.w, ∃ u ≤ last, (path u).1.w = i) ∧
    (∀ i ≤ t.f, ∃ u ≤ last, (path u).1.f = i) ∧
    (∀ i ≤ j, ∃ u ≤ last, (path u).2 = i) ∧
    CoveredPair f (along a path last) k last

theorem extend {f a : History} {b k : Nat} {P : Clocks → Nat → Prop} {t : Clocks} {j : Nat}
    (hf : Steps f b) (ha : Steps a b) (endpoints : f k = a t.a)
    (lower : Joint P t j) : Six f a P k t j := by
  obtain ⟨n,bound,path,hz,he,move,eq,ca,cm,cw,cf,cj⟩ := lower
  refine ⟨n,bound,path,hz,he,move,eq,ca,cm,cw,cf,cj,?_⟩
  apply coverage
  apply pair hf (along_steps ha hz move)
  simpa [along,he] using endpoints

end TypedCore.Loop
