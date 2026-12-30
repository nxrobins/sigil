import StreamDisclosure.Session
namespace StreamDisclosure
open StreamCursor StreamLine StreamBudget StreamController

/-- Independent policy premises. Both missing and negative decisions fail
    closed. No constructor here grants access to any stream. -/
structure Review where
  line : Option Bool := none
  completion : Option Bool := none
  progress : Option Bool := none
  deriving DecidableEq, Repr

def permitted (a : Review) : Prop := a.line = some true ∧ a.completion = some true

instance (a : Review) : Decidable (permitted a) := by unfold permitted; infer_instance

structure Report where
  answer : Option Bytes
  detail : Option (Nat × List (List Nat))
  deriving DecidableEq, Repr

def point (m : Nat × Reg) : List Nat :=
  [m.1,m.2.2] ++ StreamController.Controls.status m.2.1

def answerOf (s : Summary) :=
  if s.unused = [] ∧ s.reg.1 = .normal (.stop .ok) then some s.sink else none

def report (a : Review) (s : Summary) : Report :=
  ⟨answerOf s,if a.progress = some true then some (s.unused.length,s.points.map point)
    else none⟩

/-- Only the trusted coordinator chooses the context and obtains a fresh
    run. A caller cannot supply a claim to test for acceptance. -/
def inspect (a : Review) (i : Image) (e : Engine) (p : Policy) (b : Nat)
    (xs : Bytes) (cs : List Pulse) : Option Report :=
  if permitted a ∧ checked i = true ∧ gate p ∧ b < 2^64
  then some (report a (erase (session i e p b xs cs))) else none

/-- The row and policy are private inputs. Grammar errors and denials
    both yield the same absent value. -/
def fresh (a : Review) (i : Image) (e : Engine) (row : List Nat) : Option Report := do
  let (p,b,xs,cs) ← Words.parse row
  inspect a i e p b xs cs

def pack : Option Report → List Nat
  | none => [0]
  | some out =>
    let value := match out.answer with
      | none => [0,0]
      | some ys => 1 :: StreamLine.Controls.bytes ys
    match out.detail with
    | none => 1 :: value
    | some (unused,ms) => 2 :: value ++ [unused,ms.length] ++ ms.flatten

variable {a : Review} {i : Image} {p : Policy} {b : Nat} {e : Engine}
  {xs ys : Bytes} {cs : List Pulse} {row : List Nat}

theorem silent (no : ¬ permitted a) (i e row) : fresh a i e row = none := by
  cases h : Words.parse row <;> simp [fresh,h,inspect,no]

theorem default_closed (i e row) : pack (fresh {} i e row) = [0] := by
  rw [silent (by simp [permitted])]
  rfl

theorem bad_image (no : checked i = false) (a e row) : fresh a i e row = none := by
  cases h : Words.parse row <;> simp [fresh,h,inspect,no]

theorem denied (parsed : Words.parse row = some (p,b,xs,cs)) (no : ¬Granted p) (a i e) :
    pack (fresh a i e row) = [0] := by
  have refused := mt (gate_ok (decoded parsed).1).mp no
  simp [fresh,parsed,inspect,refused,pack]

theorem quiet (a i e p b xs ys cs) (line : through xs = through ys) :
    inspect a i e p b xs cs = inspect a i e p b ys cs := by
  unfold inspect
  split
  next ok => rw [same_line ok.2.1 line]
  rfl

theorem private_tail {other}
    (one : Words.parse row = some (p,b,xs,cs)) (two : Words.parse other = some (p,b,ys,cs))
    (line : through xs = through ys) (a i e) :
    pack (fresh a i e row) = pack (fresh a i e other) := by
  simp [fresh,one,two,quiet a i e p b xs ys cs line]

theorem no_progress {z : Report} (no : a.progress ≠ some true)
    (got : fresh a i e row = some z) : z.detail = none := by
  cases h : Words.parse row with
  | none => simp [fresh,h] at got
  | some t =>
    rcases t with ⟨q,c,source,pulses⟩
    simp [fresh,h,inspect] at got
    rw [←got.2]; simp [report,no]

end StreamDisclosure
