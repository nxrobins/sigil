import ReadHelpers.Check

namespace ReadStartup.Callback
open ReadHelpers ReadRuntime

/-- The two Extern tests observe absence, the required kind or any other
    kind. Each is a separate observation at the caller boundary. -/
inductive Lookup where
  | missing | wrong | found
  deriving DecidableEq, Repr

structure Exports where
  memory : Lookup
  bump : Lookup
  deriving DecidableEq, Repr

def both : Exports := ⟨.found,.found⟩

inductive Op where
  | capture | resolve | test | deny | invoke | unwrap
  | memory | present | kind | fault | global | pair | read | skip
  deriving DecidableEq, Repr

/-- link_ffi_imports closure 5, Guest::run, get_guest_memory_and_bump
    and the FnOnce body. Cleanup holes are kept at their original PCs.
    For the two Extern switches, flag=true means the expected variant. -/
def graph : Program Op := [
  [(.capture,.call 1 1),(.skip,.ret)],
  [(.resolve,.call 2 1),(.test,.branch 2 3 (some 12)),(.skip,.next 5),
   (.skip,.next 4),(.deny,.next 7),(.invoke,.call 3 6),(.unwrap,.next 13),
   (.skip,.next 8),(.skip,.ret),(.skip,.impossible),(.skip,.impossible),
   (.skip,.impossible),(.skip,.impossible),(.skip,.next 8)],
  [(.memory,.next 1),(.present,.branch 2 3 (some 17)),(.fault,.next 5),
   (.kind,.branch 2 4),(.skip,.next 6),(.skip,.next 13),(.global,.next 7),
   (.present,.branch 8 9 (some 17)),(.fault,.next 11),(.kind,.branch 8 10),
   (.skip,.next 12),(.skip,.next 13),(.pair,.next 13),(.skip,.ret),
   (.skip,.impossible),(.skip,.impossible),(.skip,.impossible),(.skip,.impossible)],
  [(.read,.next 1),(.skip,.ret)]]

abbrev Operation := Int → Int → Bool → Option Run

inductive Value where
  | args (p n : Int)
  | looking (p n : Int) (value : Lookup)
  | failed
  | ready (p n : Int)
  | response (x : Option Run)
  | done (x : Option Run) (raw : Option Int)
  deriving DecidableEq, Repr

def finish (x : Option Run) := Value.done x (x.map (·.exit.raw))

def step (e : Exports) (op : Operation) : Op → Value → Option (Bool × Value)
  | .capture, .args p n | .resolve, .args p n => some (false,.args p n)
  | .memory, .args p n => some (false,.looking p n e.memory)
  | .global, .looking p n .found => some (false,.looking p n e.bump)
  | .present, .looking p n k => some (k != .missing,.looking p n k)
  | .kind, .looking p n k => some (k == .found,.looking p n k)
  | .fault, .looking .. => some (false,.failed)
  | .pair, .looking p n .found => some (false,.ready p n)
  | .test, .failed => some (true,.failed)
  | .test, .ready p n | .invoke, .ready p n => some (false,.ready p n)
  | .deny, .failed => some (false,.done none (some (-500)))
  | .read, .ready p n => some (false,.response (op p n false))
  | .unwrap, .response x => some (false,finish x)
  | .skip, v => some (false,v)
  | _, _ => none

def execute (e op p n) (fuel := 24) :=
  start graph (step e op) (.args p n) fuel

def route (e : Exports) :=
  let head := [(0,0),(1,0)]
  let error := atFn 1 [1,3,4,7,8] ++ [(0,1)]
  let ok := atFn 1 [1,2,5] ++ atFn 3 [0,1] ++ atFn 1 [6,13,8] ++ [(0,1)]
  head ++ match e.memory with
    | .missing => atFn 2 [0,1,2,5,13] ++ error
    | .wrong => atFn 2 [0,1,3,2,5,13] ++ error
    | .found => atFn 2 [0,1,3,4,6,7] ++ match e.bump with
      | .missing => atFn 2 [8,11,13] ++ error
      | .wrong => atFn 2 [9,8,11,13] ++ error
      | .found => atFn 2 [9,10,12,13] ++ ok

def answer (e : Exports) (op : Operation) (p n : Int) : Done Value :=
  ⟨if e = both then finish (op p n false) else .done none (some (-500)),route e⟩

theorem complete (e op p n) : execute e op p n = some (answer e op p n) := by
  rcases e with ⟨m,b⟩
  cases m <;> cases b <;> rfl

theorem bounded (e op p n fuel) :
    execute e op p n fuel = if (route e).length ≤ fuel then some (answer e op p n) else none :=
  exact_steps (complete e op p n) fuel

theorem once (e) :
    (route e).count (3,0) = (if e = both then 1 else 0) ∧
    (route e).count (2,6) = (if e.memory = .found then 1 else 0) ∧
    (route e).length ≤ 24 := by
  rcases e with ⟨m,b⟩
  cases m <;> cases b <;> decide +kernel

theorem absent {e} (miss : e ≠ both) (op p n) :
    execute e op p n = some ⟨.done none (some (-500)),route e⟩ ∧ (3,0) ∉ route e := by
  have no := (once e).1
  rw [if_neg miss] at no
  exact ⟨by rw [complete,answer,if_neg miss], List.count_eq_zero.mp no⟩

end ReadStartup.Callback
