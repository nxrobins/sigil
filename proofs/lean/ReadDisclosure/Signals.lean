import ReadProvider.Witness

namespace ReadDisclosure
open CsvRead ReadRuntime

/-- The observable error partition. Several private causes share a code. -/
inductive Failure where
  | bad | forbidden | missing | large | internal
  deriving DecidableEq, Repr

def Failure.code : Failure → Nat
  | .bad => 400
  | .forbidden => 403
  | .missing => 404
  | .large => 413
  | .internal => 500

def collapse : Issue → Failure
  | .malformed => .bad
  | .forbidden => .forbidden
  | .io | .unresolved => .missing
  | .longPath | .tooLarge => .large
  | .reserve | .copy => .internal

theorem codes (e) : (collapse e).code = e.code := by cases e <;> rfl

/-- This partition is defined from the host response, independently of
    the actual guest report, private history, pointer and trace hooks. -/
inductive Signal where
  | failure (why : Failure)
  | exhausted (budget : Nat)
  | returned (line : Bytes) (fileLength : Nat)
  deriving DecidableEq, Repr

def summarize (b : Nat) : Response → Signal
  | .error e => .failure (collapse e)
  | .data _ xs =>
    if xs.length < b then .returned (header xs) xs.length else .exhausted b

inductive Output where
  | trapped (message display : String)
  | fuel (consumed : Nat) (display : String)
  | ok (output : Bytes) (consumed : Nat)
  deriving DecidableEq, Repr

def trap (code : Nat) :=
  let msg := "tool returned error (" ++ toString code ++ ")"
  Output.trapped msg ("tool trapped: " ++ msg)

def fuel (n : Nat) :=
  Output.fuel n ("tool exhausted fuel budget after " ++ toString n ++ " units")

def render : Signal → Output
  | .failure why => trap why.code
  | .exhausted b => fuel b
  | .returned ys n => .ok ys (n+1)

theorem separate (x y : Failure) :
    trap x.code = trap y.code ↔ x = y := by cases x <;> cases y <;> decide +kernel

theorem injective (x y) : render x = render y ↔ x = y := by
  cases x <;> cases y <;> simp only [render, Signal.failure.injEq, Signal.exhausted.injEq,
    Signal.returned.injEq, separate] <;> simp [trap,fuel] <;> grind

inductive Mode where
  | disabled | filtered | enabled
  deriving DecidableEq, Repr

abbrev Hook := String × Int × Nat

structure Event where
  target : String
  level : String
  message : String
  shim : String
  resultCode : Int
  outputBytes : Nat
  deriving DecidableEq, Repr

def record (t : Hook) : Event :=
  ⟨"sigil_runtime::ffi","TRACE","ffi_shim_exit",t.1,t.2.1,t.2.2⟩

def listen (m : Mode) (hs : List Hook) : List Event :=
  if m = .enabled then hs.map record else []

def announced : Signal → List Hook
  | .failure .forbidden => denial
  | _ => []

structure View where
  output : Output
  events : List Event
  deriving DecidableEq, Repr

def view (m : Mode) (s : Signal) : View :=
  ⟨render s, listen m (announced s)⟩

theorem exact_view (m x y) : view m x = view m y ↔ x = y := by
  exact ⟨fun eq => (injective x y).mp (congrArg View.output eq),congrArg (view m)⟩

theorem visible_iff (m s) : (view m s).events ≠ [] ↔
    m = .enabled ∧ s = .failure .forbidden := by
  cases m <;> cases s <;> simp [view,listen] <;> try rfl
  rename_i why
  cases why <;> decide

end ReadDisclosure
