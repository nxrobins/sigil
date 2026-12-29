import DigestHost.Service

namespace DigestHost.Listing
open HttpExchange.Listing (Graph walk)
open KeyValue (Stage Resource)

structure Code where
  dispatch : Graph
  wrapper : Graph
  runner : Graph
  inner : Graph
  output : Graph
  deriving DecidableEq

/-- Per-function end sentinel equals the number of MIR blocks.
    Empty rows omit unwind and impossible-discriminant edges. -/
def code : Code := ⟨[[1],[2]],[[1],[2],[3]],HttpShim.Listing.runner,
  [[1],[2],[4,5,3],[],[7],[6],[11],[8],[9],[10],[11],[16],[],[],[],[]],
  [[1],[2],[3],[5,6,4],[],[7],[10],[8,9,4],[9],[10],[11]]⟩

inductive Stop where
  | exports | invalid | failed | delivered
  deriving Repr, DecidableEq

def stop (c : Call) (r : Resource) : Path → Stop
  | .exports => .exports
  | .invalid _ => .invalid
  | .accepted xs => if transfer c r xs = .delivered then .delivered else .failed

/-- One nested invocation in each frame. Empty frames were not entered. -/
structure Frames where
  dispatch : List Nat
  wrapper : List Nat
  runner : List Nat
  inner : List Nat
  output : List Nat
  deriving DecidableEq, Repr

def frames (s : Stop) : Frames :=
  ⟨[0,1,2],[0,1,2,3],
   if s = .exports then [0,1,3,4,7,8,14] else [0,1,2,5,6,13,8,14],
   match s with
   | .exports => []
   | .invalid => [0,1,2,5,6,11,16]
   | _ => [0,1,2,4,7,8,9,10,11,16],
   match s with
   | .exports | .invalid => []
   | .failed => [0,1,2,3,6,10,11]
   | .delivered => [0,1,2,3,5,7,8,9,10,11]⟩

def Good (g : Graph) (xs : List Nat) := xs.head? = some 0 ∧ walk g 0 xs.tail g.length

noncomputable instance (g xs) : Decidable (Good g xs) := by unfold Good; infer_instance

def Paths (g : Code) (f : Frames) :=
  Good g.dispatch f.dispatch ∧ Good g.wrapper f.wrapper ∧ Good g.runner f.runner ∧
  (if 5 ∈ f.runner then Good g.inner f.inner else f.inner = []) ∧
  (if 8 ∈ f.inner then Good g.output f.output else f.output = [])

noncomputable instance (g f) : Decidable (Paths g f) := by unfold Paths; infer_instance

theorem compiled (s) : Paths code (frames s) := by cases s <;> decide

theorem counts (s) :
    (frames s).wrapper.count 0 = 1 ∧
    (frames s).inner.count 4 = (if s = .delivered ∨ s = .failed then 1 else 0) ∧
    (frames s).output.count 0 = (frames s).inner.count 4 ∧
    (frames s).output.count 8 = (if s = .delivered then 1 else 0) := by
  cases s <;> decide

/-- Interleave the callee before resuming its caller. The return sentinel
    belongs to the callee. The public reply follows the outermost return. -/
inductive PC where
  | dispatch (n : Nat)
  | wrapper (n : Nat)
  | runner (n : Nat)
  | inner (n : Nat)
  | output (n : Nat)
  deriving Repr, DecidableEq

def linear (f : Frames) :=
  (f.dispatch.take 1).map PC.dispatch ++ (f.wrapper.take 2).map PC.wrapper ++
  (f.runner.take 4).map PC.runner ++ (f.inner.take 6).map PC.inner ++
  f.output.map PC.output ++ (f.inner.drop 6).map PC.inner ++
  (f.runner.drop 4).map PC.runner ++ (f.wrapper.drop 2).map PC.wrapper ++
  (f.dispatch.drop 1).map PC.dispatch

theorem order (s) :
    (linear (frames s)).take 4 = [.dispatch 0,.wrapper 0,.wrapper 1,.runner 0] ∧
    (linear (frames s)).reverse.take 5 =
      [.dispatch 2,.dispatch 1,.wrapper 3,.wrapper 2,.runner 14] ∧
    (linear (frames s)).count (.dispatch 2) = 1 := by cases s <;> decide

theorem enters (s) :
    (.output 0 ∈ linear (frames s) ↔ s = .delivered ∨ s = .failed) ∧
    (.output 8 ∈ linear (frames s) ↔ s = .delivered) := by
  cases s <;> decide

end DigestHost.Listing
