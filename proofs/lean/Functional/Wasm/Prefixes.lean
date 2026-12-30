import Functional.Wasm.Agreement

namespace Functional.Wasm

open Pilot

abbrev Snapshot := List Event × Nat

def total (a : Snapshot) := debits a.1 + a.2

def Advances (a b : Snapshot) : Prop :=
  total a = total b ∧ (a.1 = b.1 ∨ ∃ e, b.1 = e :: a.1)

def Chain (f : Nat → Snapshot) (budget : Nat) : Prop :=
  f 0 = ([],budget) ∧ ∀ n, Advances (f n) (f (n+1))

theorem chain_monotone {f : Nat → Snapshot} {b : Nat} (h : Chain f b)
    {m n : Nat} (hm : m ≤ n) :
    (f m).1 <:+ (f n).1 ∧ total (f m) = total (f n) := by
  induction hm with
  | refl => exact ⟨List.suffix_rfl, rfl⟩
  | @step n _ ih =>
    refine ⟨ih.1.trans ?_, ih.2.trans (h.2 n).1⟩
    rcases (h.2 n).2 with he | ⟨e, he⟩
    · rw [he]; exact List.suffix_rfl
    · rw [he]; exact List.suffix_cons _ _

theorem chain_length {f : Nat → Snapshot} {b : Nat} (h : Chain f b)
    {n len : Nat} (hl : len ≤ (f n).1.length) :
    ∃ k ≤ n, (f k).1.length = len := by
  induction n with
  | zero =>
    simp [h.1] at hl
    exact ⟨0, by omega, by simp [h.1, hl]⟩
  | succ n ih =>
    by_cases hle : len ≤ (f n).1.length
    · obtain ⟨k, hk, he⟩ := ih hle
      exact ⟨k, by omega, he⟩
    · refine ⟨n+1, by omega, ?_⟩
      rcases (h.2 n).2 with he | ⟨e,he⟩
      · rw [he] at hle
        omega
      · rw [he, List.length_cons] at hl ⊢
        omega

theorem matching_prefix {f g : Nat → Snapshot} {b : Nat} (hf : Chain f b) (hg : Chain g b)
    {m n : Nat} (eq : f m = g n) (i : Nat) (hi : i ≤ m) :
    ∃ j ≤ n, f i = g j := by
  obtain ⟨sf,tf⟩ := chain_monotone hf hi
  rw [eq] at sf tf
  obtain ⟨j,hj,hl⟩ := chain_length hg sf.length_le
  obtain ⟨sg,tg⟩ := chain_monotone hg hj
  have equal := List.suffix_iff_eq_drop.mp sg
  rw [hl, ← List.suffix_iff_eq_drop.mp sf] at equal
  refine ⟨j,hj,Prod.ext equal.symm ?_⟩
  have t := tf.trans tg.symm
  unfold total at t
  rw [equal] at t
  omega

def snap (w : Config) : Snapshot := (w.trace,w.fuel)

set_option maxHeartbeats 1000000 in
theorem advances_inst (xs : Array UInt8) (i : Inst) (k : Code) (labels : List Label)
    (ls s : Stack) (f : Nat) (tr : List Event) :
    Advances (tr,f) (snap (instructionStep xs i k labels ls s f tr)) := by
  cases i <;> simp only [instructionStep]
  all_goals repeat' split
  all_goals simp [Advances, snap, total, debits, Nat.add_comm, Nat.add_left_comm]

theorem advances_step (xs : Array UInt8) (c : Config) :
    Advances (snap c) (snap (step xs c)) := by
  rcases c with ⟨pc, f, tr⟩
  cases pc with
  | halt => exact ⟨rfl, .inl rfl⟩
  | live code lbl ls s =>
    cases code with
    | op i k => exact advances_inst xs i k lbl ls s f tr
    | _ =>
      simp only [step]
      all_goals repeat' split
      all_goals first | exact ⟨rfl, .inl rfl⟩ | exact advances_inst _ _ _ _ _ _ _ _

theorem chain_wasm (s : Subject) (xs : Array UInt8) (b : Nat) :
    Chain (fun n => snap (wasm s xs b n)) b := by
  refine ⟨rfl, fun n => ?_⟩
  simp only [wasm]
  rw [compose]
  exact advances_step _ _

def stateSnap (s : State) : Snapshot := (visible s.trace,s.fuel)

def viewSnap : Lowering.View → Snapshot
  | .aligned t => stateSnap t.finalState
  | .pending s _ _ _ => stateSnap s

theorem advances_air (s : State) (op : Op) :
    Advances (stateSnap s) (stateSnap (exec s op).finalState) := by
  cases op <;> simp only [exec, State.binary, State.put, State.choose, State.transfer]
  all_goals repeat' split
  all_goals simp [Advances, stateSnap, Transition.finalState, visible, total, debits,
    Nat.add_comm] <;> omega

theorem advances_tick (q : Lowering.Image) (v : Lowering.View) :
    Advances (viewSnap v) (viewSnap (Lowering.tick q v)) := by
  unfold Lowering.tick
  split
  · split
    · exact ⟨rfl, .inl rfl⟩
    · exact advances_air _ _
    · split
      · exact ⟨rfl, .inl rfl⟩
      · rename_i f h
        simp [viewSnap, stateSnap, Advances, total, Transition.finalState, Lowering.charged,
          visible, debits, h, Nat.add_comm, Nat.add_assoc]
  · simp only [State.choose, State.transfer]
    split <;> exact ⟨rfl, .inl rfl⟩
  · exact ⟨rfl, .inl rfl⟩

theorem chain_metered (s : Subject) (xs : Array UInt8) (b : Nat) :
    Chain (fun n => viewSnap (metered s xs b n)) b := by
  refine ⟨rfl, fun n => ?_⟩
  simp only [metered]
  rw [Lowering.compose]
  exact advances_tick _ _

theorem chain_air (s : Subject) (xs : Array UInt8) (b : Nat) :
    Chain (fun n => stateSnap (air s xs b n).finalState) b := by
  refine ⟨rfl, fun n => ?_⟩
  simp only [air, sequence]
  cases run (source s) n (initial (source s) xs b) with
  | next t =>
    simp only [resume, run, Functional.step]
    cases fetch (source s) t.frame with
    | none => exact ⟨rfl, .inl rfl⟩
    | some op =>
      simp only
      have h := advances_air t op
      cases he : exec t op <;> rw [he] at h <;> exact h
  | _ => exact ⟨rfl, .inl rfl⟩

theorem observed_snap {t : Transition} {w : Config} (h : observe t = some w) :
    stateSnap t.finalState = snap w := by
  cases t with
  | next => contradiction
  | done => simp [observe] at h; subst w; rfl
  | failed f => cases f <;> simp [observe] at h; subst w; rfl


/-- No unconditional success premise. Even on an exhausted run all read,
    successful debit and return events and the remaining budget match at
    every observable prefix. Internal control steps may stutter. -/
theorem validated_prefixes {s : Subject} {a0 a1 a2 selection inner outer : ByteArray}
    (h : check s a0 a1 a2 selection inner outer = true)
    (xs : Array UInt8) (hx : xs.size ≤ 4096) (b : Nat) (v : Snapshot) :
    let a := fun n => stateSnap (air s xs b n).finalState
    let m := fun n => viewSnap (metered s xs b n)
    let w := fun n => snap (wasm s xs b n)
    ((∃ n, a n = v) ↔ (∃ n, w n = v)) ∧
      ((∃ n, m n = v) ↔ (∃ n, w n = v)) := by
  have eq (i j k : Nat) (hi : nAir xs ≤ i) (hj : 2*nAir xs ≤ j) (hk : nWasm xs ≤ k) :
      stateSnap (air s xs b i).finalState = snap (wasm s xs b k) ∧
        viewSnap (metered s xs b j) = snap (wasm s xs b k) := by
    obtain ⟨p, fn, _, _, _, _, _, _, _, hp, hf, hm, hw, he⟩ :=
      validated_execution h xs hx b j k hj hk
    subst p fn
    refine ⟨observed_snap ((air_result s xs hx b i hi).trans (congrArg some he.symm)), ?_⟩
    unfold metered
    rw [hm]
    exact observed_snap hw
  have ha := chain_air s xs b
  have hm := chain_metered s xs b
  have hw := chain_wasm s xs b
  constructor <;> constructor <;> rintro ⟨n,rfl⟩
  · have e := eq (nAir xs+n) (2*nAir xs) (nWasm xs) (by omega) (by omega) (by omega)
    obtain ⟨j,_,hj⟩ := matching_prefix ha hw e.1 n (by omega)
    exact ⟨j,hj.symm⟩
  · have e := eq (nAir xs) (2*nAir xs) (nWasm xs+n) (by omega) (by omega) (by omega)
    obtain ⟨j,_,hj⟩ := matching_prefix hw ha e.1.symm n (by omega)
    exact ⟨j,hj.symm⟩
  · have e := eq (nAir xs) (2*nAir xs+n) (nWasm xs) (by omega) (by omega) (by omega)
    obtain ⟨j,_,hj⟩ := matching_prefix hm hw e.2 n (by omega)
    exact ⟨j,hj.symm⟩
  · have e := eq (nAir xs) (2*nAir xs) (nWasm xs+n) (by omega) (by omega) (by omega)
    obtain ⟨j,_,hj⟩ := matching_prefix hw hm e.2.symm n (by omega)
    exact ⟨j,hj.symm⟩

theorem no_fault (s : Subject) (xs : Array UInt8) (hx : xs.size ≤ 4096) (b n : Nat)
    {r : Result} (h : (wasm s xs b n).pc = .halt r) :
    (∃ v, r = .returned v) ∨ r = .exhausted := by
  have hw := wasm_result s xs hx b (n + nWasm xs) (by omega)
  unfold wasm at hw h
  rw [compose] at hw
  cases he : walk xs n (start (body s) xs b) with
  | mk pc f tr =>
    rw [he] at h hw
    change pc = _ at h
    subst pc
    rw [halted] at hw
    have ok := expected_halts s xs b
    simpa [← hw] using ok

theorem only_fuel (s : Subject) (xs : Array UInt8) (hx : xs.size ≤ 4096) (b n : Nat)
    {x k lbl ls stack}
    (h : (wasm s xs b n).pc = .live (.op (.call x) k) lbl ls stack) :
    x = 0 ∧ ∃ t, stack = .i32 1 :: t := by
  have hn {r : Result} (bad : (step xs (wasm s xs b n)).pc = .halt r) :
      (∃ v, r = .returned v) ∨ r = .exhausted := by
    apply no_fault s xs hx b (n+1)
    unfold wasm
    rw [compose]
    exact bad
  cases he : wasm s xs b n with
  | mk pc f tr =>
    rw [he] at h hn
    change pc = _ at h
    subst pc
    cases x with
    | succ x =>
      have := hn (r := .forbidden (x+1)) (by cases stack <;> rfl)
      simp at this
    | zero =>
      cases stack with
      | nil =>
        have := hn (r := .forbidden 0) rfl
        simp at this
      | cons v rest =>
        cases v with
        | i64 =>
          have := hn (r := .forbidden 0) rfl
          simp at this
        | i32 a =>
          by_cases ha : a = 1
          · exact ⟨rfl,rest,by rw [ha]⟩
          · have := hn (r := .trap) (by simp only [step, instructionStep, if_pos ha])
            simp at this

theorem visible_recorded {xs : Array UInt8} {tr : List Event}
    (h : recorded ⟨xs⟩ tr) : recorded ⟨xs⟩ (visible tr) := by
  induction tr with
  | nil => trivial
  | cons e tr ih =>
    cases e <;> simp [recorded,visible] at h ⊢
    all_goals first | exact ih h | exact ⟨h.1, ih h.2⟩

theorem authorized_reads {s : Subject} {a0 a1 a2 selection inner outer : ByteArray}
    (h : check s a0 a1 a2 selection inner outer = true)
    (xs : Array UInt8) (hx : xs.size ≤ 4096) (b n : Nat) :
    recorded ⟨xs⟩ (wasm s xs b n).trace := by
  obtain ⟨m, hm⟩ := (validated_prefixes h xs hx b (snap (wasm s xs b n))).1.mpr ⟨n,rfl⟩
  have ht := congrArg Prod.fst hm
  change visible (air s xs b m).finalState.trace = (wasm s xs b n).trace at ht
  rw [← ht]
  exact visible_recorded (all_prefixes_accounted (source s) xs b m).2.1

end Functional.Wasm
