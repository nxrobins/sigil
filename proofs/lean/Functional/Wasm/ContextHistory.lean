import Functional.Wasm.Nesting

namespace Functional.Wasm.Spec.Context
open Instantiation

/-- Observations include a reference awaiting a host response. For a
    pending call the whole value stack is available to check the argument. -/
abbrev Request := Option (Nat × Stack)

def signals : Term → Bool × Request
  | .plain .. => (false,none)
  | .label _ t => signals t
  | .trap .. => (true,none)
  | .reference a _ vs _ => (false,some (a,vs))

def readout (m : Machine) : Schedule.Notice × Request :=
  let pair := match m.phase with
    | .frame _ t => signals t
    | .done .exhausted => (true,none)
    | _ => (false,none)
  (⟨m.events,m.credit,pair.1⟩,pair.2)

def waiting : Focus → Request
  | .invokeHost a _ _ _ vs => some (a,vs)
  | _ => none

theorem signals_nest (p : List Scope) (t : Term) : signals (nest p t) = signals t := by
  induction p generalizing t with
  | nil => rfl
  | cons l p ih => exact ih (.label l t)

theorem signals_pack (vs : Stack) (c : Code) : signals (pack vs c) = (false,none) := by
  induction c generalizing vs with
  | op i k ih => cases i <;> first | rfl | exact ih _
  | _ => rfl

theorem aligned {r m} (h : Related r m) :
    readout m = (Schedule.focused r,waiting r.focus) := by
  cases h with
  | done r => cases r <;> rfl
  | _ => simp [readout,inside,signals_nest,signals_pack,signals,Schedule.focused,waiting]

theorem pending_safe {r m} (h : Related r m) {a vs} (req : (readout m).2 = some (a,vs)) :
    a = 0 ∧ ∃ tail, vs = .i32 1 :: tail := by
  rw [aligned h] at req
  cases h <;> simp [waiting] at req
  exact ⟨req.1.symm,_,req.2.symm⟩

/-- One monotone clock for the entire run. The right-open interval for
    a source step includes the intermediate trap cleanup, when present.
    A zero-width interval still has related endpoints. -/
structure Timing (p : Nat → Nat → Prop) (limit : Nat) (atStep : Nat → Nat) : Prop where
  initial : atStep 0 = 0
  endpoints : ∀ i ≤ limit, p i (atStep i)
  intervals : ∀ i < limit, atStep i ≤ atStep (i+1) ∧ atStep (i+1) ≤ atStep i+2 ∧
    ∀ j, atStep i ≤ j → j < atStep (i+1) → p i j

theorem stretch {p : Nat → Nat → Prop} (hz : p 0 0)
    (hs : ∀ i j, p i j → p (i+1) j ∨ p (i+1) (j+1) ∨ p i (j+1) ∧ p (i+1) (j+2))
    (n : Nat) : ∃ clk, Timing p n clk := by
  induction n with
  | zero =>
    refine ⟨fun _ => 0,rfl,?_,?_⟩
    · intro i hi
      obtain rfl : i = 0 := by omega
      exact hz
    · intro i hi
      omega
  | succ n ih =>
    obtain ⟨clk,h⟩ := ih
    have here := h.endpoints n (Nat.le_refl _)
    obtain ⟨last,stop,inc,small,all⟩ :
        ∃ t, p (n+1) t ∧ clk n ≤ t ∧ t ≤ clk n+2 ∧
          ∀ j, clk n ≤ j → j < t → p n j := by
      rcases hs n (clk n) here with now | one | ⟨middle,two⟩
      · exact ⟨_,now,by omega,by omega,by intros; omega⟩
      · exact ⟨_,one,by omega,by omega,fun j lo hi => (show j = clk n by omega) ▸ here⟩
      · refine ⟨_,two,by omega,by omega,?_⟩
        intro j lo hi
        rcases show j = clk n ∨ j = clk n + 1 by omega with h | h
        · rwa [h]
        · rwa [h]
    refine ⟨fun i => if i ≤ n then clk i else last,by simp [h.initial],?_,?_⟩
    · intro i hi
      split
      · exact h.endpoints i (by omega)
      · obtain rfl : i = n+1 := by omega
        exact stop
    · intro i hi
      by_cases he : i = n
      · subst i
        simpa [show ¬ n+1 ≤ n by omega] using And.intro inc (And.intro small all)
      · simpa [show i ≤ n by omega,show i+1 ≤ n by omega] using h.intervals i (by omega)

theorem elapsed {p n clk} (h : Timing p n clk) (i : Nat) (hi : i ≤ n) :
    clk i ≤ 2*i := by
  induction i with
  | zero => simp [h.initial]
  | succ i ih =>
    have := (h.intervals i hi).2.1
    have := ih (by omega)
    omega

theorem every_tick {p n clk} (h : Timing p n clk) (j : Nat) (hj : j < clk n) :
    ∃ i < n, p i j ∧ (p (i+1) (j+1) ∨ p i (j+1)) := by
  suffices ex : ∃ i < n, clk i ≤ j ∧ j < clk (i+1) by
    obtain ⟨i,hi,lo,up⟩ := ex
    have inside := (h.intervals i hi).2.2
    refine ⟨i,hi,inside j lo up,?_⟩
    by_cases last : j+1 = clk (i+1)
    · exact .inl (last.symm ▸ h.endpoints _ hi)
    · exact .inr (inside _ (by omega) (by omega))
  have aux (k : Nat) (hk : k ≤ n) (le : j < clk k) : ∃ i < n, clk i ≤ j ∧ j < clk (i+1) := by
    induction k with
    | zero => rw [h.initial] at le; omega
    | succ k ih =>
      by_cases hi : clk k ≤ j
      · exact ⟨k,hk,hi,le⟩
      · exact ih (by omega) (by omega)
  exact aux n (Nat.le_refl _) hj

def pairing (s : Subject) (xs : Array UInt8) (b i j : Nat) :=
  Related (execute s xs b i) (history s xs b j)

theorem synchronizes (s : Subject) (xs : Array UInt8) (hx : xs.size ≤ 4096)
    (b limit : Nat) : ∃ clk, Timing (pairing s xs b) limit clk := by
  apply stretch
  · exact .live [] (body s).code _ [] b []
  · intro i j rel
    exact pilot_step s xs hx b i rel

def finalState : Config → Machine
  | ⟨.halt r,f,tr⟩ => ⟨.done r,f,tr⟩
  | ⟨.live ..,f,tr⟩ => ⟨.invalid,f,tr⟩

theorem end_related {m c} (h : Related (embed c) m)
    (halted : (∃ v, c.pc = .halt (.returned v)) ∨ c.pc = .halt .exhausted) :
    m = finalState c := by
  rcases c with ⟨pc,f,tr⟩
  cases pc with
  | live => simp at halted
  | halt => cases h; rfl

theorem end_reached {s xs b clk} (h : Timing (pairing s xs b) (7*nWasm xs) clk)
    (hx : xs.size ≤ 4096) (j : Nat) (hj : clk (7*nWasm xs) ≤ j) :
    history s xs b j = finalState (expected s xs b) := by
  have rel := h.endpoints _ (Nat.le_refl _)
  unfold pairing at rel
  rw [finishes s xs hx b _ (Nat.le_refl _)] at rel
  have done := end_related rel (expected_halts s xs b)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  clear hj
  induction k with
  | zero => exact done
  | succ k ih =>
    change tick _ (history s xs b (clk (7*nWasm xs)+k)) = _
    rw [ih]
    cases expected s xs b with
    | mk pc f es => cases pc <;> rfl

theorem total_time {s xs b clk} (h : Timing (pairing s xs b) (7*nWasm xs) clk)
    (hx : xs.size ≤ 4096) : clk (7*nWasm xs) ≤ 2753184 := by
  refine Nat.le_trans (elapsed h _ (Nat.le_refl _)) ?_
  unfold nWasm
  omega

theorem every_state {s xs b clk} (h : Timing (pairing s xs b) (7*nWasm xs) clk)
    (hx : xs.size ≤ 4096) (j : Nat) :
    ∃ i ≤ 7*nWasm xs, pairing s xs b i j := by
  by_cases hj : j < clk (7*nWasm xs)
  · obtain ⟨i,hi,rel,_⟩ := every_tick h j hj
    exact ⟨i,Nat.le_of_lt hi,rel⟩
  · refine ⟨_,Nat.le_refl _,?_⟩
    unfold pairing
    rw [end_reached h hx j (by omega),← end_reached h hx _ (Nat.le_refl _)]
    exact h.endpoints _ (Nat.le_refl _)

/-- Genuine reductions stop at a result. The total evaluator repeats
    terminal states only to simplify statements about all prefixes. -/
def Step (world : World) (m q : Machine) : Prop :=
  (∃ ls t, m.phase = .frame ls t) ∧ q = tick world m

inductive Path (world : World) (m : Machine) : Nat → Machine → Prop where
  | start : Path world m 0 m
  | more {n x y} : Path world m n x → Step world x y → Path world m (n+1) y

theorem path_eq {s m n x} (p : Path s m n x) : x = run s m n := by
  induction p with
  | start => rfl
  | more _ h ih => rw [h.2,ih,run]

def reaches (s : Subject) (xs : Array UInt8) (b : Nat) :=
  Path (staged (body s) xs) (startAt (body s) xs b)

theorem stop_bound {s xs b clk} (h : Timing (pairing s xs b) (7*nWasm xs) clk)
    (hx : xs.size ≤ 4096) {n m} (p : reaches s xs b n m) : n ≤ clk (7*nWasm xs) := by
  cases p with
  | start => omega
  | @more j x _ prev step =>
    obtain ⟨ls,t,live⟩ := step.1
    apply Classical.byContradiction
    intro late
    have eq : x = history s xs b j := path_eq prev
    rw [eq,end_reached h hx j (by omega)] at live
    cases he : expected s xs b with
    | mk pc f es => cases pc <;> simp [he,finalState] at live

theorem valid {s xs b clk} (h : Timing (pairing s xs b) (7*nWasm xs) clk)
    (hx : xs.size ≤ 4096) (j : Nat) : (history s xs b j).phase ≠ .invalid := by
  obtain ⟨i,_,rel⟩ := every_state h hx j
  unfold pairing at rel
  generalize history s xs b j = m at *
  generalize execute s xs b i = r at rel
  cases rel <;> simp [inside]


theorem witness (s : World) (m : Machine) (n : Nat)
    (safe : ∀ i, (run s m i).phase ≠ .invalid) : ∃ i ≤ n, Path s m i (run s m n) := by
  induction n with
  | zero => exact ⟨0,Nat.le_refl _,.start⟩
  | succ n ih =>
    obtain ⟨i,le,prev⟩ := ih
    cases h : (run s m n).phase with
    | invalid => exact False.elim (safe n h)
    | frame ls t => exact ⟨i+1,by omega,.more prev ⟨⟨ls,t,h⟩,rfl⟩⟩
    | done r =>
      refine ⟨i,by omega,?_⟩
      rw [run]
      have fix : tick s (run s m n) = run s m n := by
        cases e : run s m n with
        | mk ph f es => rw [e] at h; change ph = _ at h; subst ph; rfl
      rwa [fix]

theorem no_divergence {s xs b clk} (h : Timing (pairing s xs b) (7*nWasm xs) clk)
    (hx : xs.size ≤ 4096) :
    ¬ ∃ states : Nat → Machine, states 0 = startAt (body s) xs b ∧
      ∀ j, Step (staged (body s) xs) (states j) (states (j+1)) := by
  rintro ⟨states,hz,steps⟩
  have seen (n : Nat) : reaches s xs b n (states n) := by
    induction n with
    | zero => rw [hz]; exact .start
    | succ n ih => exact .more ih (steps n)
  have := stop_bound h hx (seen (clk (7*nWasm xs)+1))
  omega

def Replies (m q : Machine) : Prop :=
  ∀ a vs, (readout m).2 = some (a,vs) →
    a = 0 ∧ (∃ tail, vs = .i32 1 :: tail) ∧ (readout m).1.refused = false ∧
    match m.credit with
    | 0 => readout q = (⟨m.events,0,true⟩,none)
    | n+1 => readout q = (⟨.debit :: m.events,n,false⟩,none)

theorem replies (fn : Body) (xs : Array UInt8) {r m} (h : Related r m) :
    Replies m (tick (staged fn xs) m) := by
  intro a vs req
  obtain ⟨eq,tail⟩ := pending_safe h req
  refine ⟨eq,tail,?_⟩
  rw [aligned h] at req ⊢
  cases h with
  | pending p k ls tail f tr =>
    rw [aligned (answer_step fn xs p k ls tail f tr)]
    cases f <;> exact ⟨rfl,rfl⟩
  | _ => simp [waiting] at req

theorem finished {s xs b clk} (h : Timing (pairing s xs b) (7*nWasm xs) clk)
    (hx : xs.size ≤ 4096) {n m} (p : reaches s xs b n m)
    (halt : ¬ ∃ q, Step (staged (body s) xs) m q) :
    m = finalState (expected s xs b) := by
  have fix : tick (staged (body s) xs) m = m := by
    cases m with
    | mk ph f es =>
      cases ph with
      | frame ls t => exact False.elim (halt ⟨_,⟨ls,t,rfl⟩,rfl⟩)
      | _ => rfl
  have stable (k : Nat) : history s xs b (n+k) = m := by
    induction k with
    | zero => exact (path_eq p).symm
    | succ k ih =>
      change tick _ (history s xs b (n+k)) = _
      rw [ih,fix]
  rw [← stable (clk (7*nWasm xs)),end_reached h hx _ (by omega)]


/-- Use the same focused clock as the four-way schedule. Each hidden
    reduction is also related to a specific point on that history. -/
structure Checked (s : Subject) (xs : Array UInt8) (b : Nat) : Prop where
  clock : ∃ clk, Timing (pairing s xs b) (7*nWasm xs) clk ∧
    clk (7*nWasm xs) ≤ 2753184 ∧
    (∀ j < clk (7*nWasm xs), ∃ i < 7*nWasm xs, pairing s xs b i j ∧
      (pairing s xs b (i+1) (j+1) ∨ pairing s xs b i (j+1))) ∧
    ∀ j ≥ clk (7*nWasm xs), history s xs b j = finalState (expected s xs b)
  coverage : ∀ j, ∃ i ≤ 7*nWasm xs, pairing s xs b i j ∧
    readout (history s xs b j) =
      (Schedule.focused (execute s xs b i),waiting (execute s xs b i).focus)
  requests : ∀ j, Replies (history s xs b j) (history s xs b (j+1))
  valid : ∀ j, (history s xs b j).phase ≠ .invalid
  complete : ∃ n ≤ 2753184, reaches s xs b n (finalState (expected s xs b))
  bounded : ∀ n m, reaches s xs b n m → n ≤ 2753184 ∧ m = history s xs b n
  stopped : ∀ n m, reaches s xs b n m → (¬ ∃ q, Step (staged (body s) xs) m q) →
    m = finalState (expected s xs b)
  finite : ¬ ∃ states : Nat → Machine, states 0 = startAt (body s) xs b ∧
    ∀ j, Step (staged (body s) xs) (states j) (states (j+1))

theorem checked (s : Subject) (xs : Array UInt8) (hx : xs.size ≤ 4096) (b : Nat) :
    Checked s xs b := by
  obtain ⟨clk,h⟩ := synchronizes s xs hx b (7*nWasm xs)
  have safe := valid h hx
  have limit := total_time h hx
  refine ⟨⟨clk,h,limit,every_tick h,end_reached h hx⟩,?_,?_,safe,?_,?_,
    fun _ _ => finished h hx,no_divergence h hx⟩
  · intro j
    obtain ⟨i,hi,rel⟩ := every_state h hx j
    exact ⟨i,hi,rel,aligned rel⟩
  · intro j
    obtain ⟨_,_,rel⟩ := every_state h hx j
    exact replies _ _ rel
  · obtain ⟨i,hi,path⟩ := witness (staged (body s) xs) (startAt (body s) xs b)
      (clk (7*nWasm xs)) safe
    rw [← end_reached h hx _ (Nat.le_refl _)]
    exact ⟨i,Nat.le_trans hi limit,path⟩
  · intro n m path
    exact ⟨Nat.le_trans (stop_bound h hx path) limit,path_eq path⟩

end Functional.Wasm.Spec.Context
