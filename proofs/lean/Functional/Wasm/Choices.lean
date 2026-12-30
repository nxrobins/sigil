import Functional.Wasm.Authority

namespace Functional.Wasm.Security
open Spec Spec.Context Spec.Instantiation

/-- A public context choice names only discarded counts. -/
inductive Choice where
  | usual
  | cut (operands instructions : Nat)
deriving DecidableEq, Repr

def strip : Code → Nat → Code
  | k,0 => k
  | .op _ k,n+1 | .loop _ k,n+1 | .block _ k,n+1 | .cond _ _ k,n+1 => strip k n
  | .stop,_ => .stop

def trimTerm (v c : Nat) : Term → Term
  | .label l t => .label l (trimTerm v c t)
  | .trap vs k => .trap (vs.drop v) (strip k c)
  | other => other

def chosen (w : World) (x : Machine) : Choice → Machine
  | .usual => tick w x
  | .cut v c => match x.phase with
    | .frame ls t => ⟨.frame ls (trimTerm v c t), x.credit,x.events⟩
    | _ => x

theorem strip_append (k r : Code) : strip (Context.append k r) (length k) = r := by
  induction k <;> simp_all [Context.append,strip,length]

theorem under_scopes (v c : Nat) (p : List Scope) (t : Term) :
    trimTerm v c (nest p t) = nest p (trimTerm v c t) := by
  induction p generalizing t with
  | nil => rfl
  | cons l p ih => exact ih (.label l t)

inductive ChosenRule (w : World) : Choice → Machine → Machine → Prop where
  | usual {x y} : Context.Step w x y → y.phase ≠ .invalid → ChosenRule w .usual x y
  | cut {p gone kept ls pre out f tr} :
    (gone ≠ [] ∨ pre ≠ .stop) →
    ChosenRule w (.cut (List.length gone) (length pre))
      (inside p (.trap (gone ++ kept) (Context.append pre out)) ls f tr)
      (inside p (.trap kept out) ls f tr)

theorem actual_choice {w x y} (d : FrameRule w x y) : ∃ ch, ChosenRule w ch x y := by
  have ok : y.phase ≠ .invalid := by cases d <;> simp
  rcases frame_step d with step | cut
  · exact ⟨_,.usual step ok⟩
  cases cut with
  | @cut p gone kept ls k out f tr tail ne =>
    obtain ⟨pre,rfl⟩ := decompose tail
    exact ⟨_,.cut (gone := gone) (kept := kept) (ne.imp_right append_ne.mp)⟩

theorem valid_choice {w c x y} (h : ChosenRule w c x y) :
    FrameRule w x y ∧ chosen w x c = y := by
  cases h with
  | usual step ok => exact ⟨move_rule (.inl step) ok,step.2.symm⟩
  | @cut p gone kept ls pre out f tr ne =>
    exact ⟨.descend (lift_rule p (.trapInstrs (before := gone) (after := kept) ne)),by
      simp [chosen,inside,under_scopes,trimTerm,strip_append]⟩

def Follows (w : World) (path : Nat → Machine) (n : Nat) (ch : Nat → Choice) :=
  ∀ i < n, ChosenRule w (ch i) (path i) (path (i+1))

theorem schedule_total {w m path n} (p : Context.Trace w m path n) :
    ∃ ch, Follows w path n ch := by
  have loc (i : Nat) : ∃ c, i < n → ChosenRule w c (path i) (path (i+1)) := by
    by_cases h : i < n
    · obtain ⟨c,e⟩ := actual_choice (p.2 i h)
      exact ⟨c,fun _ => e⟩
    · exact ⟨.usual,fun h' => False.elim (h h')⟩
  exact ⟨fun i => Classical.choose (loc i), fun i => Classical.choose_spec (loc i)⟩

theorem lockstep {w m x y n ch} (l : Context.Trace w m x n) (r : Context.Trace w m y n)
    (ls : Follows w x n ch) (rs : Follows w y n ch) : ∀ j ≤ n, x j = y j := by
  intro j hj
  induction j with
  | zero => exact l.1.trans r.1.symm
  | succ j ih => rw [← (valid_choice (ls j hj)).2,← (valid_choice (rs j hj)).2,ih (by omega)]

def Enabled (w : World) (x : Machine) (c : Choice) := ∃ y, ChosenRule w c x y

theorem enabled_same {w m x y n ch} (l : Context.Trace w m x n) (r : Context.Trace w m y n)
    (ls : Follows w x n ch) (rs : Follows w y n ch) :
    ∀ c, Enabled w (x n) c ↔ Enabled w (y n) c := by
  intro c
  rw [lockstep l r ls rs n (Nat.le_refl _)]

/-- After refusal, any remaining step only unwinds labels or discards instructions. -/
theorem refusal_unwinds {world : World} {ls t f tr} (refused : (signals t).1 = true) :
  signals t = (true, none) ∧
  (inspect world ls f tr t = .abort ∨ ∃ u, inspect world ls f tr t = .step u ls f tr ∧
                                        signals u = (true,none)) := by
  induction t with
  | plain | reference => contradiction
  | trap vs k =>
    refine ⟨rfl,?_⟩
    rw [inspect]
    split
    · exact .inr ⟨_,rfl,rfl⟩
    · exact .inl rfl
  | label l t ih =>
    obtain ⟨now,after⟩ := ih refused
    refine ⟨now,.inr ?_⟩
    rcases after with bare | ⟨u,step,h⟩
    · rw [inspect,bare]
      exact ⟨_,rfl,rfl⟩
    · rw [inspect,step]
      exact ⟨_,rfl,h⟩

theorem frozen_readout {s x y} (r : (readout x).1.refused = true) (step : Move s x y) :
  readout y = readout x := by
  rcases step with ⟨⟨ls,t,e⟩,rfl⟩ | cut
  · rcases x with ⟨ph,f,tr⟩
    change ph = _ at e
    subst ph
    obtain ⟨now,after⟩ := refusal_unwinds (world:=s) (ls:=ls) (t:=t) (f:=f) (tr:=tr) r
    rcases after with bare | ⟨u,h,h'⟩
    · simp [tick,bare,Context.frame,readout,now]
    · simp [tick,h,Context.frame,readout,now,h']
  · exact (quiet cut).1

theorem alternatives {s m left right n} (l : Prefix s m left n) (r : Prefix s m right n) :
    left n = right n ∨
    readout (left n) = readout (right n) ∧ (readout (left n)).1.refused = true := by
  induction n with
  | zero => exact .inl (l.1.trans r.1.symm)
  | succ n ih =>
    have a := l.2 n (Nat.lt_succ_self _)
    have b := r.2 n (Nat.lt_succ_self _)
    have old := ih ⟨l.1, fun i hi => l.2 i (by omega)⟩ ⟨r.1, fun i hi => r.2 i (by omega)⟩
    have stuck (obs : readout (left n) = readout (right n)) (ref : (readout (left n)).1.refused = true) :
        readout (left (n+1)) = readout (right (n+1)) ∧ (readout (left (n+1))).1.refused = true := by
      rw [frozen_readout ref a, frozen_readout (show (readout (right n)).1.refused = true by rwa [← obs]) b]
      exact ⟨obs,ref⟩
    rcases old with eq | ⟨obs,ref⟩
    · have obs := congrArg readout eq
      rcases a with a | cut
      · rcases b with b | cut
        · exact .inl (a.2.trans ((congrArg (tick s) eq).trans b.2.symm))
        · exact .inr (stuck obs (by rw [eq]; exact (quiet cut).2.1))
      · exact .inr (stuck obs (quiet cut).2.1)
    · exact .inr (stuck obs ref)

theorem common_observations {s xs b left right n}
    (l : RunsByRules s xs b left n) (r : RunsByRules s xs b right n) :
    ∀ j ≤ n, readout (left j) = readout (right j) := by
  intro j hj
  have a := shorten l hj
  have d := shorten r hj
  rcases alternatives (to_prefix a) (to_prefix d) with e | ⟨e,_⟩
  · exact congrArg readout e
  · exact e

theorem strong_funded {s xs b left right n}
    (hx : xs.size ≤ 4096) (hb : need s xs ≤ b)
    (l : RunsByRules s xs b left n) (r : RunsByRules s xs b right n) :
    ∀ j ≤ n, left j = right j := by
  intro j hj
  have a := shorten l hj
  have d := shorten r hj
  rcases alternatives (to_prefix a) (to_prefix d) with e | ⟨_,ref⟩
  · exact e
  obtain ⟨_,_,t,_,sched,_⟩ := (rule_agreement s xs hx b).executions left j a
  obtain ⟨last,_,clock,_,eq,_,all,_⟩ := sched
  have endpoint := all last (Nat.le_refl _)
  rw [eq] at endpoint
  rw [endpoint.2] at ref
  exact False.elim ((Nat.not_lt_of_ge hb) (((Schedule.refusals s xs hx b).1.1).mp ⟨t.a,ref⟩))

/-- The public scheduler cannot name a target machine. Even for
    partial discards it names only the two sizes. Equal raw starts
    enable the same choices and each enabled choice is deterministic. -/
def Matched (w : World) (l r : Nat → Machine) (n : Nat) :=
  ∃ ch, Follows w l n ch ∧ Follows w r n ch

theorem replay_choices {w m x n ch} (left : Context.Trace w m x n)
    (moves : Follows w x n ch) :
    ∃ y, Context.Trace w m y n ∧ Follows w y n ch ∧ ∀ i ≤ n, y i = x i := by
  let replay : Nat → Machine := Nat.rec m (fun i q => chosen w q (ch i))
  have eq (i : Nat) (hi : i ≤ n) : replay i = x i := by
    induction i with
    | zero => exact left.1.symm
    | succ i ih =>
      change chosen w (replay i) (ch i) = _
      rw [ih (by omega)]
      exact (valid_choice (moves i hi)).2
  have follows : Follows w replay n ch := by
    intro i hi
    rw [eq i (by omega),eq _ hi]
    exact moves i hi
  exact ⟨replay,⟨rfl,fun i hi => (valid_choice (follows i hi)).1⟩,follows,eq⟩

theorem matched_prefix {w m x y n} (left : Context.Trace w m x n) (right : Context.Trace w m y n)
    (sched : Matched w x y n) (i : Nat) (hi : i ≤ n) :
    x i = y i ∧ ∀ c, Enabled w (x i) c ↔ Enabled w (y i) c := by
  obtain ⟨ch,l,r⟩ := sched
  refine ⟨lockstep left right l r i hi,?_⟩
  exact enabled_same (n := i) (m := m) (ch := ch)
    ⟨left.1,fun j hj => left.2 j (by omega)⟩ ⟨right.1,fun j hj => right.2 j (by omega)⟩
    (fun j hj => l j (by omega)) (fun j hj => r j (by omega))

end Functional.Wasm.Security
