import Functional.Wasm.ContextHistory

/- A context can expose just part of the instructions surrounding TRAP.
   The deterministic machine consumes the entire surrounding sequence.
   Here each legal nonempty sublist may be removed separately. -/
namespace Functional.Wasm.Spec.Context
open Instantiation

/-- Count only the top-level instructions. A nested block in a suffix
    is one instruction and can only be discarded as a whole. -/
def length : Code → Nat
  | .stop => 0
  | .op _ k | .block _ k | .loop _ k | .cond _ _ k => length k + 1

inductive Tail (out : Code) : Code → Prop where
  | refl : Tail out out
  | op {i k} : Tail out k → Tail out (.op i k)
  | block {b k} : Tail out k → Tail out (.block b k)
  | loop {b k} : Tail out k → Tail out (.loop b k)
  | cond {t e k} : Tail out k → Tail out (.cond t e k)

theorem tail_smaller {out c : Code} (p : Tail out c) :
    c = out ∨ length out < length c := by
  induction p with
  | refl => exact .inl rfl
  | _ =>
    right
    rw [length]
    rename_i ih
    rcases ih with rfl | lt
    · omega
    · omega

/-- The innermost region has stack top first, so removing values
    immediately before TRAP removes a prefix. The rest of the frame
    and all enclosing labels remain present. -/
inductive Cleanup : Machine → Machine → Prop where
  | cut {p : List Scope} {gone kept ls : Stack} {k out : Code} {f tr} :
    Tail out k → (gone ≠ [] ∨ k ≠ out) →
    Cleanup (inside p (.trap (gone ++ kept) k) ls f tr) (inside p (.trap kept out) ls f tr)

def Move (world : World) (x y : Machine) := Step world x y ∨ Cleanup x y

def pendingCount : Term → Nat
  | .label _ t => pendingCount t
  | .trap vs k => vs.length + length k
  | _ => 0

def rank (m : Machine) : Nat :=
  match m.phase with
  | .frame _ t => pendingCount t
  | _ => 0

theorem count_nest (p : List Scope) (t : Term) : pendingCount (nest p t) = pendingCount t := by
  induction p generalizing t with
  | nil => rfl
  | cons l p ih => exact ih (.label l t)

theorem smaller {x y} (p : Cleanup x y) : rank y < rank x := by
  cases p with
  | @cut p gone kept ls k out f tr rest ne =>
    simp only [rank,inside,count_nest,pendingCount,List.length_append]
    have h : gone ≠ [] → 0 < gone.length := by cases gone <;> simp
    rcases tail_smaller rest with rfl | lt
    · have := h (ne.resolve_right (by simp))
      omega
    · omega

theorem quiet {x y} (p : Cleanup x y) :
    readout y = readout x ∧ (readout x).1.refused = true ∧ (readout x).2 = none := by
  cases p
  simp [readout,inside,signals_nest,signals]

theorem positive_iff (vs : Stack) (k : Code) :
    0 < vs.length + length k ↔ vs ≠ [] ∨ k ≠ .stop := by
  cases vs <;> cases k <;> simp [length] <;> omega

theorem clean (s : World) (p : List Scope) (vs ls : Stack) (k : Code)
    (f : Nat) (tr : List Event) (h : 0 < rank (inside p (.trap vs k) ls f tr)) :
    tick s (inside p (.trap vs k) ls f tr) = inside p (.trap [] .stop) ls f tr := by
  simp only [rank,inside,count_nest,pendingCount,positive_iff] at h
  apply lifted
  rw [inspect,if_pos ((discard_iff vs k).mpr h)]

/-- Every partial discard either reaches the maximal cleanup or has
    the same next maximal cleanup. -/
theorem diamond (s : World) {x y} (p : Cleanup x y) :
    y = tick s x ∨ (0 < rank y ∧ tick s y = tick s x) := by
  have hx : 0 < rank x := Nat.lt_of_le_of_lt (Nat.zero_le _) (smaller p)
  cases p with
  | @cut p gone kept ls k out f tr rest ne =>
    rw [clean s _ _ _ _ _ _ hx]
    by_cases hy : 0 < rank (inside p (.trap kept out) ls f tr)
    · exact .inr ⟨hy,clean s _ _ _ _ _ _ hy⟩
    · simp only [rank,inside,count_nest,pendingCount,positive_iff] at hy
      obtain ⟨rfl,rfl⟩ : kept = [] ∧ out = .stop := by simpa using hy
      exact .inl rfl

def Matches (s : World) (d x : Machine) : Prop :=
  x = d ∨ (0 < rank d ∧ 0 < rank x ∧ tick s x = tick s d ∧ readout x = readout d)

theorem equivalent {s d x} (h : Matches s d x) :
    tick s x = tick s d ∧ readout x = readout d := by
  rcases h with rfl | ⟨_,_,next,out⟩
  · exact ⟨rfl,rfl⟩
  · exact ⟨next,out⟩

theorem progress {s d x y} (h : Matches s d x) (step : Move s x y) :
    y = tick s d ∨ (Matches s d y ∧ rank y < rank x) := by
  obtain ⟨next,out⟩ := equivalent h
  rcases step with normal | cleanup
  · exact .inl (normal.2.trans next)
  rcases diamond s cleanup with done | ⟨hy,agree⟩
  · exact .inl (done.trans next)
  have positive : 0 < rank d := by
    rcases h with rfl | ⟨hd,_⟩
    · exact Nat.lt_trans hy (smaller cleanup)
    · exact hd
  exact .inr ⟨.inr ⟨positive,hy,agree.trans next,(quiet cleanup).1.trans out⟩,smaller cleanup⟩

/-- Every finite prefix uses one monotone indexing of the canonical
    reduction history. Stuttering always strictly decreases the number
    of operands and instructions still to be discarded at this trap. -/
def Prefix (s : World) (m : Machine) (xs : Nat → Machine) (n : Nat) :=
  xs 0 = m ∧ ∀ j < n, Move s (xs j) (xs (j+1))

structure Refinement (s : World) (m : Machine) (xs : Nat → Machine) (n : Nat)
    (idx : Nat → Nat) : Prop where
  zero : idx 0 = 0
  steps : ∀ j < n, idx (j+1) = idx j+1 ∨
    (idx (j+1) = idx j ∧ rank (xs (j+1)) < rank (xs j))
  same : ∀ j ≤ n, Matches s (run s m (idx j)) (xs j)

theorem refine_prefix {s m xs n} (p : Prefix s m xs n) :
    ∃ idx, Refinement s m xs n idx := by
  induction n with
  | zero =>
    refine ⟨fun _ => 0,rfl,by intros; omega,?_⟩
    intro j hj
    obtain rfl : j = 0 := by omega
    exact .inl p.1
  | succ n ih =>
    obtain ⟨idx,h⟩ := ih ⟨p.1,fun j hj => p.2 j (by omega)⟩
    obtain ⟨k,step,last⟩ : ∃ k,
        (k = idx n+1 ∨ (k = idx n ∧ rank (xs (n+1)) < rank (xs n))) ∧
        Matches s (run s m k) (xs (n+1)) := by
      rcases progress (h.same n (Nat.le_refl _)) (p.2 n (by omega)) with e | ⟨match',lt⟩
      · exact ⟨idx n+1,.inl rfl,.inl e⟩
      · exact ⟨idx n,.inr ⟨rfl,lt⟩,match'⟩
    refine ⟨fun i => if i ≤ n then idx i else k,by simp [h.zero],?_,?_⟩
    · intro j hj
      by_cases e : j = n
      · subst j
        simpa [Nat.not_succ_le_self] using step
      · simpa only [if_pos (show j ≤ n by omega),if_pos (show j+1 ≤ n by omega)] using
          h.steps j (by omega)
    · intro j hj
      split
      · exact h.same j (by omega)
      · obtain rfl : j = n+1 := by omega
        exact last

theorem active_of_rank {m} (p : 0 < rank m) : ∃ ls t, m.phase = .frame ls t := by
  rcases m with ⟨ph,f,tr⟩
  cases ph <;> simp_all [rank]

theorem active_iff {s d x} (h : Matches s d x) :
    (∃ ls t, x.phase = .frame ls t) ↔ ∃ ls t, d.phase = .frame ls t := by
  rcases h with rfl | ⟨hd,hx,_⟩
  · rfl
  · exact iff_of_true (active_of_rank hx) (active_of_rank hd)

theorem matched_path {s m xs n idx} (p : Prefix s m xs n)
    (h : Refinement s m xs n idx) (j : Nat) (hj : j ≤ n) :
    Path s m (idx j) (run s m (idx j)) := by
  induction j with
  | zero => rw [h.zero]; exact .start
  | succ j ih =>
    have prior := ih (by omega)
    rcases h.steps j hj with one | ⟨same,_⟩
    · have live : ∃ ls t, (xs j).phase = .frame ls t := by
        rcases p.2 j hj with normal | part
        · exact normal.1
        · exact active_of_rank (Nat.lt_of_le_of_lt (Nat.zero_le _) (smaller part))
      rw [one]
      exact .more prior ⟨(active_iff (h.same j (by omega))).mp live,rfl⟩
    · rwa [same]

theorem eventually {s : World} {d : Machine} {xs : Nat → Machine}
    (all : ∀ j, Move s (xs j) (xs (j+1))) (j : Nat) (h : Matches s d (xs j)) :
    ∃ k > j, xs k = tick s d := by
  rcases progress h (all j) with e | ⟨h',lt⟩
  · exact ⟨j+1,by omega,e⟩
  · obtain ⟨k,after,e⟩ := eventually all (j+1) h'
    exact ⟨k,by omega,e⟩
termination_by rank (xs j)

theorem infinite_map {s : World} {m : Machine} {xs : Nat → Machine}
    (first : xs 0 = m) (all : ∀ j, Move s (xs j) (xs (j+1)))
    (n : Nat) : ∃ j, xs j = run s m n := by
  induction n with
  | zero => exact ⟨0,first⟩
  | succ n ih =>
    obtain ⟨j,e⟩ := ih
    obtain ⟨k,_,eq⟩ := eventually all j (.inl e)
    exact ⟨k,eq⟩

theorem no_request {m : Machine} (p : 0 < rank m) :
    (readout m).2 = none := by
  have sig (t : Term) (h : 0 < pendingCount t) : (signals t).2 = none := by
    induction t with
    | label _ _ ih => exact ih h
    | _ => first | rfl | contradiction
  obtain ⟨ls,t,eq⟩ := active_of_rank p
  simp only [rank,eq] at p
  simp [readout,eq,sig t p]

theorem response_safe {s d x y} (h : Matches s d x) (step : Move s x y)
    (answered : Replies d (tick s d)) : Replies x y := by
  intro a vs p
  rcases h with rfl | ⟨_,positive,_⟩
  · rcases step with normal | cut
    · rw [normal.2]
      exact answered _ _ p
    · rw [(quiet cut).2.2] at p
      contradiction
  · rw [no_request positive] at p
    contradiction

theorem safe_match {s d x} (h : Matches s d x) (safe : d.phase ≠ .invalid) :
    x.phase ≠ .invalid := by
  rcases h with rfl | ⟨_,p,_⟩
  · exact safe
  · obtain ⟨_,_,e⟩ := active_of_rank p
    simp [e]

theorem maximal {s d x} (h : Matches s d x)
    (halt : ¬ ∃ y, Move s x y) : x = d ∧ ¬ ∃ y, Step s d y := by
  have stopped : ¬ ∃ ls t, x.phase = .frame ls t :=
    fun a => halt ⟨_,.inl ⟨a,rfl⟩⟩
  have eq : x = d := h.resolve_right fun p => stopped (active_of_rank p.2.1)
  subst x
  exact ⟨rfl,fun ⟨_,p⟩ => stopped p.1⟩

theorem eventually_stops (s : Subject) (xs : Array UInt8) (b : Nat)
    (proof : Checked s xs b) :
    ¬ ∃ path : Nat → Machine, path 0 = startAt (body s) xs b ∧
      ∀ j, Move (staged (body s) xs) (path j) (path (j+1)) := by
  rintro ⟨path,first,all⟩
  obtain ⟨n,_,done⟩ := proof.complete
  obtain ⟨j,e⟩ := infinite_map first all n
  rw [← path_eq done] at e
  have live : ∃ ls t, (path j).phase = .frame ls t := by
    rcases all j with step | part
    · exact step.1
    · exact active_of_rank (Nat.lt_of_le_of_lt (Nat.zero_le _) (smaller part))
  rw [e] at live
  cases he : expected s xs b with
  | mk pc f es => cases pc <;> simp [he,finalState] at live


theorem no_skip {s m xs n idx} (h : Refinement s m xs n idx) {j : Nat}
    (hj : j ≤ n) (i : Nat) (hi : i ≤ idx j) : ∃ k ≤ j, idx k = i := by
  induction j with
  | zero => rw [h.zero] at hi; exact ⟨0,by omega,by rw [h.zero]; omega⟩
  | succ j ih =>
    by_cases old : i ≤ idx j
    · obtain ⟨k,hk,e⟩ := ih (by omega) old
      exact ⟨k,by omega,e⟩
    · have := h.steps j hj
      exact ⟨j+1,Nat.le_refl _,by omega⟩

/-- All legal trap context choices. Prefixes may stop before a response.
    A complete finite execution must have no enabled reduction. -/
structure AllChoices (s : Subject) (xs : Array UInt8) (b : Nat) : Prop where
  canonical : Checked s xs b
  traces : ∀ path n, Prefix (staged (body s) xs) (startAt (body s) xs b) path n →
    ∃ idx, Refinement (staged (body s) xs) (startAt (body s) xs b) path n idx ∧
      (∀ j ≤ n, idx j ≤ 2753184 ∧ (path j).phase ≠ .invalid ∧
        readout (path j) = readout (history s xs b (idx j))) ∧
      (∀ i ≤ idx n, ∃ j ≤ n, idx j = i) ∧
      (∀ j < n, Replies (path j) (path (j+1))) ∧
      ((¬ ∃ next, Move (staged (body s) xs) (path n) next) →
        path n = finalState (expected s xs b))
  finite : ¬ ∃ path : Nat → Machine, path 0 = startAt (body s) xs b ∧
    ∀ j, Move (staged (body s) xs) (path j) (path (j+1))

theorem all_choices (s : Subject) (xs : Array UInt8) (hx : xs.size ≤ 4096) (b : Nat) :
    AllChoices s xs b := by
  have sound := checked s xs hx b
  refine ⟨sound,?_,eventually_stops s xs b sound⟩
  intro path n p
  obtain ⟨idx,h⟩ := refine_prefix p
  refine ⟨idx,h,?_,no_skip h (Nat.le_refl _),?_,?_⟩
  · intro j hj
    have a := h.same j hj
    exact ⟨(sound.bounded _ _ (matched_path p h j hj)).1,
      safe_match a (sound.valid _),(equivalent a).2⟩
  · intro j hj
    exact response_safe (h.same j (by omega)) (p.2 j hj) (sound.requests _)
  · intro halt
    obtain ⟨eq,stop⟩ := maximal (h.same n (Nat.le_refl _)) halt
    exact eq.trans (sound.stopped _ _ (matched_path p h n (Nat.le_refl _)) stop)

end Functional.Wasm.Spec.Context
