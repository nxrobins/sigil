import Std

namespace Fallible

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

-- A Result tag lives in a four-byte field. An Option None has no payload.
-- No operation may inspect a missing payload. The carrier must stay fixed.
inductive Family where
  | result | optional
  deriving DecidableEq, Repr

def ErrorOf (f : Family) (ε : Type) := match f with
  | .result => ε
  | .optional => Unit

structure Layout where
  success : Nat
  failure : Nat
  stop : Nat
  yes : Nat
  no : Nat
  deriving DecidableEq, Repr

def convention : Family → Layout
  | .result => ⟨1,0,0,1,0⟩
  | .optional => ⟨0,1,1,0,1⟩

def selectArm (d : Layout) (t : Nat) : Option Bool :=
  if t = d.yes then some true else if t = d.no then some false else none

def valid (source target : Family) (d : Layout) : Bool :=
  decide (source = target ∧ d = convention source)

-- Independent observational requirements. Only the wire representation of
-- the two constructors is fixed here. Both eliminators have to agree.
structure Preserves (source target : Family) (d : Layout) : Prop where
  same : source = target
  successes : d.success = (convention source).success
  failures : d.failure = (convention source).failure
  resume : d.success ≠ d.stop
  abort : d.failure = d.stop
  first : selectArm d d.success = some true
  second : selectArm d d.failure = some false

theorem layout_iff {s t d} : valid s t d = true ↔ Preserves s t d := by
  simp only [valid, decide_eq_true_eq]
  constructor
  · rintro ⟨rfl,rfl⟩
    cases s <;> constructor <;> decide
  · intro h
    have first := h.first
    have second := h.second
    simp only [selectArm] at first second
    split at first
    · rename_i yes
      split at second
      · contradiction
      split at second
      · rename_i no
        refine ⟨h.same, ?_⟩
        have a := h.successes
        have b := h.failures
        have c := h.abort
        cases s <;> cases d <;> simp [convention] at * <;> omega
      contradiction
    split at first <;> contradiction

-- The short-circuit case returns the very same reference. Arbitrary
-- continuations can allocate or fail, but they cannot run on this path.
inductive Exit (α ε : Type) where
  | pass (value : α)
  | stop (address : Nat) (error : ε)
  deriving Repr, DecidableEq

def Exit.tag (d : Layout) : Exit α ε → Nat
  | .pass _ => d.success
  | .stop .. => d.failure

def Exit.after (x : Exit α ε) (k : α → Exit β ε) : Exit β ε :=
  match x with
  | .pass a => k a
  | .stop p e => .stop p e

def tryWire (d : Layout) (x : Exit α ε) (k : α → Exit β ε) : Option (Exit β ε) :=
  if x.tag d = d.stop then
    match x with
    | .stop p e => some (.stop p e)
    | .pass _ => none
  else
    match x with
    | .pass a => some (k a)
    | .stop .. => none

theorem try_rule {s t d} (h : valid s t d = true)
    (x : Exit α (ErrorOf s ε)) (k : α → Exit β (ErrorOf s ε)) :
    tryWire d x k = some (x.after k) := by
  have ok := layout_iff.mp h
  cases x <;> simp [tryWire, Exit.after, Exit.tag, ok.resume, ok.abort]

def armWire (d : Layout) (x : Exit α ε) (yes : α → β) (no : Nat → ε → β) : Option β :=
  match selectArm d (x.tag d), x with
  | some true, .pass a => some (yes a)
  | some false, .stop p e => some (no p e)
  | _, _ => none

theorem match_rule {s t d} (h : valid s t d = true)
    (x : Exit α (ErrorOf s ε)) (yes : α → β) (no : Nat → ErrorOf s ε → β) :
    armWire d x yes no = some (match x with
      | .pass a => yes a
      | .stop p e => no p e) := by
  have ok := layout_iff.mp h
  cases x <;> simp [armWire, Exit.tag, ok.first, ok.second]

theorem bind_chain (x : Exit α ε) (k : α → Exit β ε) (j : β → Exit γ ε) :
    (x.after k).after j = x.after (fun a => (k a).after j) := by
  cases x <;> rfl

theorem unchanged_error (p : Nat) (e : ε) (k : α → Exit β ε) :
    (Exit.stop p e).after k = .stop p e := rfl

end Fallible
