import StreamController.Sharp

namespace StreamController
open StreamLine StreamBudget

/-- Internal witness for exact transcript replay. The caller independently
    supplies the complete pulse list including saturated transfer limits. -/
structure Transcript where
  commands : List Pulse
  observed : Observation
  deriving Repr, DecidableEq

def verifyTranscript (i : Image) (e : Engine) (p : Policy) (b : Nat)
    (source : Bytes) (cs : List Pulse) (t : Transcript) :=
  decide (cs = t.commands) && certify i e p b source cs t.observed

def readAnswer (i : Image) (e : Engine) (p : Policy) (b : Nat)
    (source : Bytes) (cs : List Pulse) (t : Transcript) : Option Bytes :=
  if cs = t.commands then answer i e p b source cs t.observed else none

variable {i j : Image} {e f : Engine} {p q : Policy} {b n : Nat}
  {source ys xs : Bytes} {cs us : List Pulse} {t v : Transcript}

theorem verified : verifyTranscript i e p b source cs t = true ↔
    cs = t.commands ∧ drive i e p b source cs = some t.observed ∧
      t.observed.unused = [] := by
  simp only [verifyTranscript,Bool.and_eq_true,decide_eq_true_eq,certified]

theorem context (one : verifyTranscript i e p b source cs t = true)
    (two : verifyTranscript j f q n xs us t = true) :
    i = j ∧ e = f ∧ p = q ∧ b = n ∧ source = xs ∧ cs = us := by
  obtain ⟨left,a,_⟩ := verified.mp one
  obtain ⟨right,z,_⟩ := verified.mp two
  obtain ⟨i,e,p,b,s,_⟩ := Binding.identity a z
  exact ⟨i,e,p,b,s,left.trans right.symm⟩

theorem unique (one : verifyTranscript i e p b source cs t = true)
    (two : verifyTranscript i e p b source cs v = true) : t = v := by
  obtain ⟨left,a,_⟩ := verified.mp one
  obtain ⟨right,z,_⟩ := verified.mp two
  have same := Option.some.inj (a.symm.trans z)
  have controls := left.symm.trans right
  cases t;cases v;congr

theorem publish (ok : readAnswer i e p b source cs t = some ys) :
    verifyTranscript i e p b source cs t = true ∧
    Granted p ∧ ys = through source ∧
    ys = (view t.observed.record.report.log.events).written ∧
    (10 ∉ ys → t.observed.memory.rest = []) ∧
    b = t.observed.record.report.log.left + ys.length +
        Tight.overhead t.observed.record.report.log.events ∧
    (∀ a, a <+: t.observed.record.report.log.events →
      SoundPrefix p a ∧ requests a ≤ 2*ys.length+4 ∧
      a.length ≤ 6*ys.length+13+WaitBound.delays a) := by
  unfold readAnswer at ok
  split at ok
  next eq =>
    have ⟨grant,y,out,last,fee,_⟩ := sound ok
    unfold answer at ok
    split at ok
    next valid =>
      have run := (certified.mp valid.1).1
      refine ⟨verified.mpr ⟨eq,certified.mp valid.1⟩,grant,y,out,last,fee,?_⟩
      intro a part
      rw [y]
      have early := prefix_safe run part
      exact ⟨early.1,early.2.2.2.2.1,(WaitBound.controller run).2 a part⟩
    contradiction
  contradiction

end StreamController
