import Functional.Wasm.Cleanup

namespace Functional.Wasm.Spec.Context
open Schedule Instantiation

/-- The four existing clocks plus a clock for the nested frame. -/
abbrev Point := Clocks × Nat

def advances (p q : Point) : Prop :=
  (Forward p.1 q.1 ∨ p.1 = q.1) ∧ Tick p.2 q.2 ∧ p.1.sum + p.2 < q.1.sum + q.2

def together (s : Subject) (xs : Array UInt8) (b : Nat) (states : Nat → Machine)
    (t : Clocks) (j : Nat) : Prop :=
  Agree (pilotRuns s xs b) t ∧
  readout (states j) = (sourceNotice (air s xs b t.a), waiting (execute s xs b t.f).focus)

/-- Finite paths are built by extending only at the right. This keeps
    the choice of earlier matching points consistent across all clocks. -/
inductive Chain (P : Clocks → Nat → Prop) : Clocks → Nat → Prop where
  | start : P zeroTime 0 → Chain P zeroTime 0
  | push {t u : Clocks} {i j : Nat} :
    Chain P t i → advances (t,i) (u,j) → P u j → Chain P u j

def Ordered (P : Clocks → Nat → Prop) (t : Clocks) (j : Nat) : Prop :=
  ∃ last ≤ t.sum + j, ∃ path : Nat → Point,
    path 0 = (zeroTime,0) ∧ path last = (t,j) ∧
    (∀ i < last, advances (path i) (path (i+1))) ∧
    ∀ i ≤ last, P (path i).1 (path i).2

theorem ordered {P t j} (w : Chain P t j) : Ordered P t j := by
  induction w with
  | start h =>
    refine ⟨0,by omega,fun _ => (zeroTime,0),rfl,rfl,by intros; omega,fun _ _ => h⟩
  | @push t u i j _ step here ih =>
    obtain ⟨n,le,path,hz,he,moves,agree⟩ := ih
    have lt : t.sum + i < u.sum + j := step.2.2
    refine ⟨n+1,by omega,fun k => if k ≤ n then path k else (u,j),by simp [hz],by simp [Nat.not_succ_le_self],?_,?_⟩
    · intro k hk
      by_cases h : k = n
      · subst k
        simpa [he,Nat.not_succ_le_self] using step
      · simpa only [if_pos (show k ≤ n by omega),if_pos (show k+1 ≤ n by omega)] using
          moves k (by omega)
    · intro k _
      dsimp only
      split
      · exact agree k (by omega)
      · exact here

theorem visits (ax : Point → Nat) (init : ax (zeroTime,0) = 0)
    (inc : ∀ p q, advances p q → Tick (ax p) (ax q))
    {n : Nat} {path : Nat → Point} (hz : path 0 = (zeroTime,0))
    (moves : ∀ k < n, advances (path k) (path (k+1)))
    (j : Nat) (hj : j ≤ ax (path n)) : ∃ k ≤ n, ax (path k) = j := by
  induction n with
  | zero =>
    rw [hz,init] at hj
    exact ⟨0,by omega,by rw [hz,init]; omega⟩
  | succ n ih =>
    by_cases prior : j ≤ ax (path n)
    · obtain ⟨k,hk,h⟩ := ih (fun i hi => moves i (by omega)) prior
      exact ⟨k,by omega,h⟩
    · have := (inc _ _ (moves n (by omega))).2
      exact ⟨n+1,by omega,by omega⟩

def Joint (P : Clocks → Nat → Prop) (t : Clocks) (j : Nat) : Prop :=
  ∃ last ≤ t.sum + j, ∃ path : Nat → Point,
    path 0 = (zeroTime,0) ∧ path last = (t,j) ∧
    (∀ i < last, advances (path i) (path (i+1))) ∧
    (∀ i ≤ last, P (path i).1 (path i).2) ∧
    (∀ k ≤ t.a, ∃ i ≤ last, (path i).1.a = k) ∧
    (∀ k ≤ t.m, ∃ i ≤ last, (path i).1.m = k) ∧
    (∀ k ≤ t.w, ∃ i ≤ last, (path i).1.w = k) ∧
    (∀ k ≤ t.f, ∃ i ≤ last, (path i).1.f = k) ∧
    ∀ k ≤ j, ∃ i ≤ last, (path i).2 = k

theorem axes (ax : Clocks → Nat)
    (inc : ∀ p q, Forward p q → Tick (ax p) (ax q))
    (p q : Point) (h : advances p q) : Tick (ax p.1) (ax q.1) := by
  rcases h.1 with step | eq
  · exact inc _ _ step
  · rw [eq]; exact ⟨by omega,by omega⟩

theorem joint_of_chain {P t j} (h : Chain P t j) : Joint P t j := by
  obtain ⟨n,hn,path,hz,he,moves,ok⟩ := ordered h
  have get (ax : Point → Nat) (z : ax (zeroTime,0) = 0)
      (inc : ∀ p q, advances p q → Tick (ax p) (ax q)) :
      ∀ k ≤ ax (t,j), ∃ i ≤ n, ax (path i) = k := by
    rw [← he]
    exact visits ax z inc hz moves
  exact ⟨n,hn,path,hz,he,moves,ok,
    get (fun u => u.1.a) rfl (axes _ (fun _ _ h => h.1)),
    get (fun u => u.1.m) rfl (axes _ (fun _ _ h => h.2.1)),
    get (fun u => u.1.w) rfl (axes _ (fun _ _ h => h.2.2.1)),
    get (fun u => u.1.f) rfl (axes _ (fun _ _ h => h.2.2.2.1)),
    get Prod.snd rfl (fun _ _ h => h.2.1)⟩

theorem observed_pair {s xs b t j} (h : Agree (pilotRuns s xs b) t)
    (r : pairing s xs b t.f j) : together s xs b (history s xs b) t j := by
  refine ⟨h,?_⟩
  have e : sourceNotice (air s xs b t.a) = focused (execute s xs b t.f) := h.2.2
  rw [e]
  exact aligned r

theorem waits (t : Clocks) (j : Nat) : advances (t,j) (t,j+1) :=
  ⟨.inr rfl,⟨Nat.le_succ _,Nat.le_refl _⟩,Nat.lt_succ_self _⟩

theorem moving {t u : Clocks} (p : Forward t u) {j k : Nat} (h : Tick j k) :
    advances (t,j) (u,k) := by
  have lt := p.2.2.2.2
  have le := h.1
  exact ⟨.inl p,h,show t.sum + j < u.sum + k by omega⟩

/-- A focused step admits at most one intermediate point. If it
    occurs, only the nested machine moves at that point. -/
theorem splice {s xs b clk t u}
    (h : Timing (pairing s xs b) (7*nWasm xs) clk)
    (p : Forward t u) (before : Agree (pilotRuns s xs b) t)
    (after : Agree (pilotRuns s xs b) u) (bound : u.f ≤ 7*nWasm xs)
    (prior : Chain (together s xs b (history s xs b)) t (clk t.f)) :
    Chain (together s xs b (history s xs b)) u (clk u.f) := by
  have last := observed_pair after (h.endpoints _ bound)
  obtain ⟨le,up⟩ := p.2.2.2.1
  by_cases same : t.f = u.f
  · exact .push prior (moving p (by rw [same]; exact ⟨by omega,by omega⟩)) last
  have eq : u.f = t.f+1 := by omega
  obtain ⟨lo,hi,between⟩ := h.intervals t.f (by omega)
  rw [← eq] at lo hi between
  by_cases jump : clk u.f = clk t.f+2
  · have mid := observed_pair before (between (clk t.f+1) (by omega) (by omega))
    exact .push (.push prior (waits _ _) mid) (moving p ⟨by omega,by omega⟩) last
  · exact .push prior (moving p ⟨lo,by omega⟩) last

theorem join_path {s xs b clk} {path : Nat → Clocks} {n : Nat}
    (h : Timing (pairing s xs b) (7*nWasm xs) clk)
    (hz : path 0 = zeroTime) (steps : ∀ i < n, Forward (path i) (path (i+1)))
    (agree : ∀ i ≤ n, Agree (pilotRuns s xs b) (path i)) (bound : (path n).f ≤ 7*nWasm xs) :
    Chain (together s xs b (history s xs b)) (path n) (clk (path n).f) := by
  induction n with
  | zero =>
    have here := observed_pair (agree 0 (by omega)) (h.endpoints _ bound)
    rw [hz,show zeroTime.f = 0 by rfl,h.initial] at here ⊢
    exact .start here
  | succ n ih =>
    have move := steps n (by omega)
    exact splice h move (agree n (by omega)) (agree _ (Nat.le_refl _)) bound
      (ih (fun i hi => steps i (by omega)) (fun i hi => agree i (by omega))
        (Nat.le_trans move.2.2.2.1.1 bound))


/-- Relate a recorded execution to a chain without skipping any of its
    steps. A repeated index consumes a real step with the four other
    clocks held fixed, including when the repetition occurs at zero. -/
theorem reindex {P Q : Clocks → Nat → Prop} {idx : Nat → Nat}
    {t : Clocks} {j : Nat} (w : Chain P t j) (hz : idx 0 = 0) (n : Nat)
    (hs : ∀ i < n, Tick (idx i) (idx (i+1))) (last : idx n = j)
    (same : ∀ i ≤ n, ∀ u, P u (idx i) → Q u i) :
    Chain Q t n := by
  induction w generalizing n with
  | start here =>
    induction n with
    | zero => exact .start (same 0 (by omega) _ (by rwa [last]))
    | succ n ih =>
      have := (hs n (by omega)).1
      exact .push (ih (fun i hi => hs i (by omega)) (by omega)
        (fun i hi => same i (by omega))) (waits _ _)
        (same _ (Nat.le_refl _) _ (by rwa [last]))
  | @push t u j k _ step here ih =>
    induction n with
    | zero =>
      obtain ⟨lo,hi⟩ : Tick j k := step.2.1
      obtain rfl : k = j := by omega
      exact .push (ih 0 hs last same) (by rw [last.symm,hz] at step; exact step)
        (same _ (Nat.le_refl _) _ (by rwa [last]))
    | succ n again =>
      have now := same (n+1) (Nat.le_refl _) u (by rwa [last])
      obtain ⟨lo,hi⟩ : Tick j k := step.2.1
      obtain ⟨a,b⟩ := hs n (by omega)
      by_cases flat : idx n = k
      · exact .push (again (fun i hi => hs i (by omega)) flat
          (fun i hi => same i (by omega))) (waits _ _) now
      have strict (eq : j = k) : Forward t u := by
        rcases step.1 with p | rfl
        · exact p
        · have lt : t.sum + j < t.sum + k := step.2.2
          omega
      by_cases still : j = k
      · exact .push (ih (n+1) hs (by omega) same)
          (moving (strict still) ⟨by omega,by omega⟩) now
      have lt : t.sum + j < u.sum + k := step.2.2
      exact .push (ih n (fun i hi => hs i (by omega)) (by omega)
        (fun i hi => same i (by omega)))
        ⟨step.1,⟨Nat.le_succ _,Nat.le_refl _⟩,show t.sum + n < u.sum + (n+1) by omega⟩ now


def within (t u : Clocks) := t.a ≤ u.a ∧ t.m ≤ u.m ∧ t.w ≤ u.w ∧ t.f ≤ u.f

theorem within_step {v t u : Clocks} (le : within v t) (p : Forward t u ∨ t = u) :
    within v u := by
  rcases p with p | rfl
  · exact ⟨Nat.le_trans le.1 p.1.1,Nat.le_trans le.2.1 p.2.1.1,
      Nat.le_trans le.2.2.1 p.2.2.1.1,Nat.le_trans le.2.2.2 p.2.2.2.1.1⟩
  · exact le

/-- Stop at the requested prefix. If the fifth clock has already
    reached a stable state, the other clocks may run to completion. -/
theorem trim {P : Clocks → Nat → Prop} {t : Clocks} {j k : Nat}
    (w : Chain P t j) (le : k ≤ j) (done : Prop)
    (stable : done → ∀ u i, k ≤ i → P u i → P u k) :
    ∃ v, within v t ∧ (done → v = t) ∧ Chain P v k := by
  induction w with
  | start h =>
    obtain rfl : k = 0 := by omega
    exact ⟨_,by simp [within],fun _ => rfl,.start h⟩
  | @push t u i j _ step here ih =>
    by_cases he : k = j
    · subst k
      exact ⟨u,by simp [within],fun _ => rfl,.push ‹Chain P t i› step here⟩
    have hi : j ≤ i+1 := step.2.1.2
    obtain ⟨v,lt,final,prev⟩ := ih (by omega)
    by_cases d : done
    · have eq := final d
      subst v
      refine ⟨u,by simp [within],fun _ => rfl,?_⟩
      rcases step.1 with move | rfl
      · exact .push prev (moving move ⟨by omega,by omega⟩) (stable d u j le here)
      · exact prev
    · exact ⟨v,within_step lt step.1,fun p => False.elim (d p),prev⟩

theorem stable_terminal {world m path n idx}
    (h : Refinement world m path n idx)
    (halt : ¬ ∃ y, Move world (path n) y) (i : Nat) (hi : idx n ≤ i) :
    run world m i = run world m (idx n) := by
  obtain ⟨_,stop⟩ := maximal (h.same n (Nat.le_refl _)) halt
  have fixed : tick world (run world m (idx n)) = run world m (idx n) := by
    cases he : run world m (idx n) with
    | mk ph f tr =>
      cases ph with
      | frame ls t => exact False.elim (stop ⟨_,⟨⟨ls,t,by rw [he]⟩,rfl⟩⟩)
      | _ => rfl
  induction i with
  | zero => rw [show idx n = 0 by omega]
  | succ i ih =>
    by_cases he : i+1 = idx n
    · rw [he]
    · rw [run,ih (by omega),fixed]


/-- The fifth clock counts genuine steps of the chosen prefix. Neither
    a partial trap cleanup nor an unanswered request is elided. -/
def PrefixAgreement (s : Subject) (xs : Array UInt8) (b : Nat) :=
  ∀ path n, Prefix (staged (body s) xs) (startAt (body s) xs b) path n →
    ∃ t, within t (limits xs) ∧
      ((¬ ∃ y, Move (staged (body s) xs) (path n) y) → t = limits xs) ∧
      Joint (together s xs b path) t n

theorem all_prefixes {s xs b clk}
    (hx : xs.size ≤ 4096) (h : Timing (pairing s xs b) (7*nWasm xs) clk)
    (w : Chain (together s xs b (history s xs b)) (limits xs) (clk (7*nWasm xs))) :
    PrefixAgreement s xs b := by
  intro path n pref
  obtain ⟨idx,refined⟩ := refine_prefix pref
  have le := stop_bound h hx (matched_path pref refined n (Nat.le_refl _))
  let done := ¬ ∃ y, Move (staged (body s) xs) (path n) y
  have stable (d : done) (u : Clocks) (i : Nat) (hi : idx n ≤ i)
      (at_i : together s xs b (history s xs b) u i) :
      together s xs b (history s xs b) u (idx n) := by
    have e : history s xs b i = history s xs b (idx n) := stable_terminal refined d i hi
    exact ⟨at_i.1,by rw [← e]; exact at_i.2⟩
  obtain ⟨t,small,final,part⟩ := trim w le done stable
  refine ⟨t,small,final,joint_of_chain (reindex part refined.zero n ?_ rfl ?_)⟩
  · intro i hi
    have := refined.steps i hi
    unfold Tick
    omega
  · intro i hi u old
    exact ⟨old.1,(equivalent (refined.same i hi)).2.trans old.2⟩

structure Schedules (s : Subject) (xs : Array UInt8) (b : Nat) : Prop where
  canonical : ∃ j, (limits xs).sum + j ≤ 4572252 ∧
    history s xs b j = finalState (expected s xs b) ∧
    Joint (together s xs b (history s xs b)) (limits xs) j
  all : PrefixAgreement s xs b

theorem schedules (s : Subject) (xs : Array UInt8) (hx : xs.size ≤ 4096) (b : Nat) :
    Schedules s xs b := by
  obtain ⟨⟨n,_,path,hz,he,step,agree,_⟩,sum⟩ := coherent s xs hx b
  obtain ⟨clk,h,limit,_,finished⟩ := (checked s xs hx b).clock
  have w := join_path h hz step agree (by rw [he]; exact Nat.le_refl _)
  rw [he] at w
  exact ⟨⟨clk (7*nWasm xs),by omega,finished _ (Nat.le_refl _),joint_of_chain w⟩,
    all_prefixes hx h w⟩

end Functional.Wasm.Spec.Context
