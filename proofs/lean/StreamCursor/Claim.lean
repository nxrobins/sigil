import StreamCursor.Completion
namespace StreamCursor
open StreamLine StreamController StreamBudget

/-- Private research data. The independent selection is the numeric plan,
    engine and image. Neither the header nor the candidate creates authority. -/
structure Claim where
  subject : Context
  plan : List Nat
  trace : Session
  deriving DecidableEq, Repr

def capture (i : Image) (e : Engine) (ws : List Nat) : Option Claim := do
  guard (checked i = true)
  let (p,b,xs,cs) ← Words.parse ws
  return ⟨StreamBudget.bind i e p b,ws,session i e p b xs cs⟩

def verifyClaim (i : Image) (e : Engine) (ws : List Nat) (z : Claim) :=
  decide (capture i e ws = some z ∧ z.trace.unused = [])

def output (i : Image) (e : Engine) (ws : List Nat) (z : Claim) : Option Bytes :=
  if verifyClaim i e ws z = true ∧ z.trace.pc.1 = .normal (.stop .ok)
    then some z.trace.handles.output else none

variable {i j : Image} {e f : Engine} {ws vs : List Nat} {z : Claim}
  {p : Policy} {b : Nat} {xs ys : Bytes} {cs : List Pulse}

theorem selected :
    capture i e ws = some z ↔ checked i = true ∧ ∃ p b xs cs,
      Words.parse ws = some (p,b,xs,cs) ∧
      z = ⟨StreamBudget.bind i e p b,ws,session i e p b xs cs⟩ := by
  cases h : Words.parse ws with
  | none => simp [capture,h]
  | some x =>
    obtain ⟨p,b,xs,cs⟩ := x
    by_cases v : checked i = true <;> simp [capture,h,guard,v,eq_comm,failure]
    constructor
    · intro eq;exact ⟨p,b,xs,cs,⟨rfl,rfl,rfl,rfl⟩,eq⟩
    rintro ⟨_,_,_,_,⟨rfl,rfl,rfl,rfl⟩,eq⟩;exact eq

theorem exact_claim : verifyClaim i e ws z = true ↔
    capture i e ws = some z ∧ z.trace.unused = [] := by
  simp [verifyClaim]

theorem unique (left : capture i e ws = some z) (right : capture j f vs = some z) :
    i = j ∧ e = f ∧ ws = vs := by
  obtain ⟨hi,p,b,xs,cs,_,rfl⟩ := selected.mp left
  obtain ⟨hj,_,_,_,_,_,eq⟩ := selected.mp right
  have ⟨sub,plan,_⟩ := Claim.mk.inj eq
  obtain ⟨layout,eng,_⟩ := Context.mk.inj sub
  exact ⟨(Stability.exact hi).trans ((congrArg reference layout).trans
    (Stability.exact hj).symm),eng,plan⟩

theorem decoded (ok : Words.parse ws = some (p,b,xs,cs)) :
    Representable p ∧ b < 2^64 ∧ ws = Words.row p b xs cs := by
  obtain ⟨rfl,r,w,fit⟩ := Words.write_back ok
  exact ⟨⟨r,w⟩,of_decide_eq_true ((List.all_eq_true.mp fit) b (by simp [Words.row])),rfl⟩

theorem correct (ok : output i e ws z = some ys) :
    checked i = true ∧ verifyClaim i e ws z = true ∧
    ∃ p b source pulses, Words.parse ws = some (p,b,source,pulses) ∧
      gate p ∧ z.trace.unused = [] ∧ ys = through source ∧
      ys = (view z.trace.events).written ∧
      (10 ∉ ys → z.trace.handles.rd = source.length) ∧
      b = z.trace.pc.2 + z.trace.handles.wr + Tight.overhead z.trace.events := by
  unfold output at ok
  split at ok
  next both =>
    cases ok
    obtain ⟨made,all⟩ := exact_claim.mp both.1
    obtain ⟨v,p,b,xs,cs,read,rfl⟩ := selected.mp made
    obtain ⟨raw,word,_⟩ := decoded read
    obtain ⟨o,run⟩ : ∃ o, StreamController.drive i e p b xs cs = some o := by
      simp [StreamController.drive,v,word]
    have ⟨auth,rest⟩ := success raw run both.2
    exact ⟨v,both.1,p,b,xs,cs,read,auth,all,rest⟩
  contradiction

theorem reject_changed (h : capture i e ws = some z) {other : Claim} (bad : other ≠ z) :
    verifyClaim i e ws other = false ∧ output i e ws other = none := by
  simp [output,verifyClaim,h,Ne.symm bad]

theorem reject_extra (h : capture i e ws = some z) {extra : List Nat} (bad : extra ≠ []) :
    output i e (ws ++ extra) z = none := by
  cases j : output i e (ws ++ extra) z with
  | none => rfl
  | some y =>
    have eq := (unique h (exact_claim.mp (correct j).2.1).1).2.2
    simp [bad] at eq

end StreamCursor
