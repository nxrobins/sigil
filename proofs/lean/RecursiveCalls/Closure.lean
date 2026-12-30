import RecursiveCalls.Progress
import DirectCalls.Locality

namespace RecursiveCalls
open Codec.Air
open DirectCalls

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

-- Each identifier is expanded at most once. Scan all possible keys so
-- an unrelated table extension cannot perturb the traversal order.
def walk (g : Graph) : Nat → List Nat → List Nat → List Nat
  | 0,_,seen => seen
  | n+1,todo,seen =>
    match todo.find? (· ∈ seen) with
    | none => seen
    | some i => walk g n (todo.erase i) ((children g i ++ seen).eraseDups)

def dependencies (g : Graph) (roots : List Nat) :=
  walk g 256 (List.range 256) roots.eraseDups

theorem persists {g todo seen i} (m : i ∈ seen) (n : Nat) : i ∈ walk g n todo seen := by
  induction n generalizing todo seen with
  | zero => exact m
  | succ n ih =>
    rw [walk]
    split
    · exact m
    exact ih (List.mem_eraseDups.mpr (List.mem_append_right _ m))

theorem found {g roots todo seen} (h : ∀ i ∈ seen, Reaches g roots i) (n : Nat) :
    ∀ i ∈ walk g n todo seen, Reaches g roots i := by
  induction n generalizing todo seen with
  | zero => exact h
  | succ n ih =>
    rw [walk]
    split
    · exact h
    rename_i j pick
    apply ih
    intro i m
    rcases List.mem_append.mp (List.mem_eraseDups.mp m) with edge|old
    · exact .edge (h j (by simpa using List.find?_some pick)) edge
    exact h i old

theorem expanded {g todo seen i j} (edge : j ∈ children g i)
    {n} (budget : todo.length ≤ n) (remaining : i ∈ todo)
    (m : i ∈ walk g n todo seen) : j ∈ walk g n todo seen := by
  induction n generalizing todo seen with
  | zero =>
    have : todo = [] := List.length_eq_zero_iff.mp (by omega)
    simp [this] at remaining
  | succ n ih =>
    rw [walk] at m ⊢
    split at m
    · rename_i none
      exact (List.find?_eq_none.mp none i remaining (decide_eq_true m)).elim
    rename_i k pick
    by_cases eq : i = k
    · subst k
      exact persists (List.mem_eraseDups.mpr (List.mem_append_left _ edge)) n
    exact ih (by rw [List.length_erase_of_mem (List.mem_of_find?_eq_some pick)]; omega)
      ((List.mem_erase_of_ne eq).mpr remaining) m

theorem reach {g : Graph} (size : g.length ≤ 256) {roots i} :
    i ∈ dependencies g roots ↔ Reaches g roots i := by
  constructor
  · exact found (fun _ m => .initial (List.mem_eraseDups.mp m)) _ _
  intro path
  induction path with
  | initial m => exact persists (List.mem_eraseDups.mpr m) _
  | edge _ link ih =>
    apply expanded link (by simp) _ ih
    unfold children at link
    split at link
    · contradiction
    exact List.mem_range.mpr (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp ‹_›).choose size)

theorem same_walk {g u roots} (eq : Unchanged g u roots)
    (n todo seen) (h : ∀ i ∈ seen, Reaches g roots i) :
    walk g n todo seen = walk u n todo seen := by
  induction n generalizing todo seen with
  | zero => rfl
  | succ n ih =>
    rw [walk,walk]
    split
    · rfl
    rename_i i pick
    have path := h i (by simpa using List.find?_some pick)
    have same : children g i = children u i := by
      unfold children
      rw [eq _ path]
    rw [←same]
    apply ih
    intro j m
    rcases List.mem_append.mp (List.mem_eraseDups.mp m) with edge|old
    · exact .edge path edge
    exact h j old
end RecursiveCalls
