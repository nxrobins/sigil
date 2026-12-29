import StreamBudget.Guarantee

namespace StreamBudget
open StreamLine

/-- All four values come from an independently selected context. Even a
    denied or empty session must bind them. The images must separately
    pass the full compiler and Wasm artifact checker. -/
structure Context where
  layout : Functional.Pilot.Layout
  engine : Engine
  policy : Policy
  budget : Nat
  deriving DecidableEq, Repr

structure Record where
  subject : Context
  report : Receipt
  deriving DecidableEq, Repr

def bind (i : Image) (e : Engine) (p : Policy) (b : Nat) : Context := ⟨i.layout,e,p,b⟩

def check (i : Image) (e : Engine) (p : Policy) (b : Nat)
    (history : List Event) (record : Record) :=
  decide (record.subject = bind i e p b) && verify i e p b history record.report

def accepts (i : Image) (e : Engine) (p : Policy) (b : Nat)
    (history : List Event) (record : Record) (ys : Bytes) :=
  check i e p b history record &&
    decide (record.report.result = .normal (.stop .ok) ∧
      ys = (view record.report.log.events).written)

variable {i : Image} {p : Policy} {b : Nat} {es : List Event} {r : Record}
  {e : Engine} {ys : Bytes}

theorem bound : check i e p b es r = true ↔
    r.subject = bind i e p b ∧ verify i e p b es r.report = true := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq]

theorem unique {other : Record} (ok : check i e p b es r = true)
    (yes : check i e p b es other = true) : r = other := by
  have context := (bound.mp ok).1.trans (bound.mp yes).1.symm
  have result := Option.some.inj (((of_decide_eq_true (bound.mp ok).2).1).symm.trans
    (of_decide_eq_true (bound.mp yes).2).1)
  cases r;cases other; congr

theorem independent {j f q n} (ok : check i e p b es r = true)
    (yes : check j f q n es r = true) :
    bind i e p b = bind j f q n :=
  (bound.mp ok).1.symm.trans (bound.mp yes).1

theorem reported (ok : accepts i e p b es r ys = true) :
    r.subject = bind i e p b ∧ checked i = true ∧ Granted p ∧
    acceptsOutput i e p es ys = true ∧
    ys = (view es).written ∧ ys = through (view es).received ∧
    (10 ∉ ys → EndRead (view es)) ∧
    b = r.report.log.left + ys.length + Tight.overhead es ∧
    ∀ pre, pre <+: es → SoundPrefix p pre := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,bound] at ok
  obtain ⟨⟨ctx,verified⟩,done,out⟩ := ok
  obtain ⟨valid,answer,eof,fee⟩ := success verified done out
  have h := (of_decide_eq_true valid).1
  obtain ⟨chk,run⟩ := checked_replay.mp h
  have grant : Granted p := by
    apply Classical.byContradiction
    intro no
    obtain ⟨off,empty⟩ := no_grants no
    cases es with
    | nil => rw [off] at run;contradiction
    | cons => rw [empty] at run;contradiction
  exact ⟨ctx,chk,grant,valid,(of_decide_eq_true valid).2.symm,
    answer,eof,fee,fun _ part => (any_cut verified part).1⟩

theorem delivers (chk : checked i = true) (grant : Granted p) (word : b < 2^64)
    {source : Bytes} (enough : 2*source.length+1 ≤ b) (engine schedule) :
    ∃ record, accepts i engine p b (session p schedule (2*source.length+4) source)
      record (through source) = true := by
  obtain ⟨r,_,done,valid,eq,_,out,_⟩ := required chk grant word (Nat.le_refl _) enough engine schedule
  refine ⟨⟨bind i engine p b,r⟩,?_⟩
  rw [eq] at valid
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,bound]
  exact ⟨⟨trivial,valid⟩,done,out.symm⟩

end StreamBudget
