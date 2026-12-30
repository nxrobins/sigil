import SolverHost.Service

namespace SolverHost.Listing
open HttpExchange.Listing (Graph walk)

structure Code where
  fuel : Graph
  auth : Graph
  entry : Graph
  text : Graph
  bridge : Graph
  core : Graph
  deriving DecidableEq

/-- Normal successors of the six functions. Each return targets the size
    sentinel. Cleanup and impossible blocks have no normal successors. -/
def code : Code := ⟨
  [[1],[2],[3],[4],[6,7,5],[],[10,8],[12],[9],[12],[11],[12],[13]],
  [[1],[2]],
  [[1],[2],[4,3],[8,7],[5],[6],[28],[28],[10,9],[28],[11],[14,13,12],[],[27],[15],[16],
   [17],[19,18,12],[28],[20],[21],[23,22],[26],[24],[25],[28],[28],[28],[32],[],[],[]],
  [[1],[2],[3]],[[1],[2]],
  [[1],[2],[3],[4],[5],[6],[7],[8],[9],[12,10],[11],[23],[13],[14],[17,16,18,15],[],
   [34],[19],[19],[20],[21],[22],[27],[24],[25],[26],[27],[35],[],[],[],[],[],[],[19]]⟩

inductive Stop where
  | denied | negative | over | exports | bounds | badText | nul
  | solve (o : Observation)
  deriving DecidableEq, Repr

def stop : Route → Stop
  | .denied => .denied
  | .negative => .negative
  | .over => .over
  | .exports => .exports
  | .bounds => .bounds
  | .badText _ => .badText
  | .nul _ => .nul
  | .solve _ o => .solve o

def charge (paid : Bool) :=
  [0,1,2,3,4,6] ++ (if paid then [10,11] else [8,9]) ++ [12,13]

def entry (s : Stop) : List Nat :=
  [0,1,2] ++ (match s with
    | .denied => [4,5,6]
    | .negative => [3,7]
    | .over => [3,8,9]
    | .exports => [3,8,10,11,13,27]
    | .bounds | .badText => [3,8,10,11,14,15,16,17,18]
    | .nul => [3,8,10,11,14,15,16,17,19,20,21,22,26]
    | .solve _ => [3,8,10,11,14,15,16,17,19,20,21,23,24,25]) ++ [28,32]

def core (o : Observation) : List Nat :=
  [0,1,2,3,4,5,6,7,8,9] ++ (match o with
    | .empty => [10,11,23,24,25,26]
    | .unknown => [12,13,14,16,34,19,20,21,22]
    | .unsat => [12,13,14,17,19,20,21,22]
    | .sat => [12,13,14,18,19,20,21,22]) ++ [27,35]

structure Frames where
  fuel : List Nat
  auth : List Nat
  entry : List Nat
  text : List Nat
  bridge : List Nat
  core : List Nat
  deriving DecidableEq, Repr

def frames (s : Stop) : Frames :=
  ⟨charge true,[0,1,2],entry s,
   match s with | .badText | .nul | .solve _ => [0,1,2,3] | _ => [],
   match s with | .solve _ => [0,1,2] | _ => [],
   match s with | .solve o => core o | _ => []⟩

def Good (g : Graph) (xs : List Nat) := xs.head? = some 0 ∧ walk g 0 xs.tail g.length
noncomputable instance (g xs) : Decidable (Good g xs) := by unfold Good; infer_instance

def Paths (g : Code) (f : Frames) :=
  Good g.fuel f.fuel ∧ Good g.auth f.auth ∧ Good g.entry f.entry ∧
    (f.text = [] ∨ Good g.text f.text) ∧
    (if 24 ∈ f.entry then Good g.bridge f.bridge ∧ Good g.core f.core
      else f.bridge = [] ∧ f.core = [])
noncomputable instance (g f) : Decidable (Paths g f) := by unfold Paths; infer_instance

theorem charged (b) : Good code.fuel (charge b) := by cases b <;> decide

theorem compiled (s) : Paths code (frames s) := by
  cases s <;> try decide
  rename_i o; cases o <;> decide

theorem counts (o) :
    (core o).count 1 = 1 ∧ (core o).count 6 = 1 ∧
    (core o).count 13 = (if o = .empty then 0 else 1) ∧
    (core o).count 21 + (core o).count 25 = 1 := by cases o <;> decide

inductive PC where
  | fuel (n : Nat) | auth (n : Nat) | entry (n : Nat) | text (n : Nat)
  | bridge (n : Nat) | core (n : Nat)
  deriving DecidableEq, Repr

def linear (f : Frames) :=
  f.fuel.map PC.fuel ++ (f.entry.take 2).map PC.entry ++ f.auth.map PC.auth ++
  ((f.entry.drop 2).take 8).map PC.entry ++ f.text.map PC.text ++
  ((f.entry.drop 10).take 6).map PC.entry ++ (f.bridge.take 1).map PC.bridge ++
  f.core.map PC.core ++ (f.bridge.drop 1).map PC.bridge ++ (f.entry.drop 16).map PC.entry

theorem order (s) :
    (linear (frames s)).take 16 = (charge true).map PC.fuel ++
      [.entry 0,.entry 1,.auth 0,.auth 1,.auth 2,.entry 2] ∧
    (linear (frames s)).count (.entry 32) = 1 := by
  cases s <;> try decide
  rename_i o; cases o <;> decide

end SolverHost.Listing
