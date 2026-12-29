import ResultWasm.Audit

namespace ResultOrigin
open Fallible
open ResultWasm (eligible Simulation publish pending)
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

-- A file identifier models the full caller-visible file, including its
-- bytes and path. Even the exact same file loses its marker on resubmission.
abbrev File := Nat × Bool

def callers (files : List Nat) : List File := files.map fun f => (f,false)

theorem no_caller {files : List Nat} {sorted : List File} (h : sorted.Perm (callers files))
    (file : Nat) : (file,true) ∉ sorted := by
  rw [h.mem_iff]
  simp [callers]

theorem only_append {files : List Nat} {sorted : List File} {bundled file : Nat}
    (h : sorted.Perm (callers files ++ [(bundled,true)])) :
    (file,true) ∈ sorted ↔ file = bundled := by
  rw [h.mem_iff]
  simp [callers]

theorem one_marker {files : List Nat} {sorted : List File} {bundled : Nat}
    (h : sorted.Perm (callers files ++ [(bundled,true)])) :
    sorted.filter Prod.snd = [(bundled,true)] := by
  have selected := h.filter Prod.snd
  have none : (callers files).filter Prod.snd = [] := by
    induction files with
    | nil => rfl
    | cons _ _ _ => simp [callers]
  rw [List.filter_append,none] at selected
  exact List.perm_singleton.mp selected

-- Study one arbitrary specialization key. A value denotes the *normalized*
-- nominal payload pair, independent of its encoding as a key. The type
-- parameter permits any representation with exact decidable equality.
inductive Event (α : Type) where
  | first (args : α)
  | reuse (args : α)
  | conflict

def advance {α : Type} [DecidableEq α] : Option α → Event α → Option α
  | none, .first a => some a
  | some a, .reuse b => if a = b then some a else none
  | _, _ => none

-- No transition continues after failure.
def run {α : Type} [DecidableEq α] (current : Option α) : List (Event α) → Option α
  | [] => current
  | e :: es => (advance current e).bind fun next => run (some next) es

theorem reuse_iff {α : Type} [DecidableEq α] (a b : α) (es : List (Event α)) :
    run (some a) es = some b ↔ a = b ∧ ∀ e ∈ es, e = .reuse a := by
  induction es with
  | nil => simp [run]
  | cons e es ih =>
    cases e with
    | first => simp [run,advance]
    | conflict => simp [run,advance]
    | reuse x =>
      by_cases h : a = x
      · subst x
        simp [run,advance,ih]
      · simp [run,advance,h,Ne.symm h]

theorem registration_iff {α : Type} [DecidableEq α] (a : α) (es : List (Event α)) :
    run none es = some a ↔ ∃ tail, es = .first a :: tail ∧ ∀ e ∈ tail, e = .reuse a := by
  cases es with
  | nil => simp [run]
  | cons e es =>
    cases e with
    | conflict => simp [run,advance]
    | reuse => simp [run,advance]
    | first b =>
      change run (some b) es = some a ↔ _
      rw [reuse_iff]
      constructor
      · rintro ⟨rfl,h⟩
        exact ⟨_,rfl,h⟩
      · rintro ⟨_,h,all⟩
        cases h
        exact ⟨rfl,all⟩

theorem distinct_refused {α : Type} [DecidableEq α] {a b : α} (neq : a ≠ b)
    (rest : List (Event α)) : run none (.first a :: .reuse b :: rest) = none := by
  simp [run,advance,neq]

-- The owner rows have the exact five fields emitted from the paired builds.
-- The Rust observer checks the append and identity link. Lean checks equality
-- of its readback, including the order-specific source and resolution IDs.
def expected : Order → List Nat
  | .libraryFirst => [0,0,1,1438,1486]
  | .toolFirst => [1,5,6,1438,1486]

def compiler := "sha256:6078926210b1848f7df436821a536c060c090941a014ecc8134f7c37728dfa7f"

def accepts (o : Order) (id : String) (owner : List Nat) (rows : Rows)
    (raw : Functional.Wasm.Bytes) saved :=
  decide (id = compiler ∧ owner = expected o) && eligible o rows raw saved

theorem exact_subject {o id owner rows raw saved} :
    accepts o id owner rows raw saved = true ↔
    (id = compiler ∧ owner = expected o) ∧
    rows = image o .aligned ∧ raw = ResultWasm.encode o .aligned ∧
      saved = dependencies o .aligned := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,ResultWasm.eligible_iff]

theorem no_swap {o other id owner rows raw saved} (diff : o ≠ other)
    (pass : accepts o id owner rows raw saved = true) (r w d) :
    accepts other id owner r w d = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have eq := (exact_subject.mp pass).1.2.symm.trans (exact_subject.mp h).1.2
  cases o <;> cases other <;> simp [expected] at eq diff

theorem contract {o id owner rows raw saved}
    (h : accepts o id owner rows raw saved = true)
    (xs : Input) (lim : xs.length ≤ 4096) (b m : Nat) :
    ∃ t, Simulation o .aligned xs b m t ∧
      (∀ s, denote o rows s xs = some (encodeAnswer xs (typedRun xs))) ∧
      publish xs t (pending .aligned xs b m) =
        if (classify xs).credits ≤ b ∧ ResultLowering.need xs ≤ m then some (requested xs) else none :=
  ResultWasm.contract (Bool.and_eq_true_iff.mp h).2 xs lim b m

end ResultOrigin
