import DirectCalls.Library

namespace DirectCalls
open Codec.Air

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def children (g : Graph) (i : Nat) :=
  match g[i]? with
  | none => []
  | some d => refs d.code

inductive Reaches (g : Graph) (roots : List Nat) : Nat → Prop where
  | initial {i} : i ∈ roots → Reaches g roots i
  | edge {i j} : Reaches g roots i → j ∈ children g i → Reaches g roots j

theorem order {g : Graph} (h : Ordered g) {i j} (edge : j ∈ children g i) : j < i := by
  unfold children at edge
  split at edge
  · contradiction
  exact h _ _ ‹_› _ edge

-- Scan identifiers once, highest first. A diamond may add a key
-- repeatedly, but its outgoing edges are expanded just once.
def sweep (g : Graph) : Nat → List Nat → List Nat
  | 0,work => work
  | n+1,work => sweep g n (if n ∈ work then children g n ++ work else work)

def keys (g : Graph) (roots : List Nat) := sweep g g.length roots

theorem retains {g work i} (h : i ∈ work) (n : Nat) : i ∈ sweep g n work := by
  induction n generalizing work with
  | zero => exact h
  | succ n ih =>
    rw [sweep]
    apply ih
    split
    · exact List.mem_append_right _ h
    exact h

theorem precise {g roots work} (h : ∀ i ∈ work, Reaches g roots i) (n : Nat) :
    ∀ i ∈ sweep g n work, Reaches g roots i := by
  induction n generalizing work with
  | zero => exact h
  | succ n ih =>
    rw [sweep]
    apply ih
    split
    · intro i hi
      rcases List.mem_append.mp hi with child|old
      · exact .edge (h n ‹_›) child
      exact h i old
    exact h

theorem outside {g work i} (ord : Ordered g) {n} (ge : n ≤ i)
    (h : i ∈ sweep g n work) : i ∈ work := by
  induction n generalizing work with
  | zero => exact h
  | succ n ih =>
    rw [sweep] at h
    have m := ih (by omega) h
    split at m
    · rcases List.mem_append.mp m with child|old
      · have := order ord child
        omega
      exact old
    exact m

theorem closed {g work i j} (ord : Ordered g) {n} (lt : i < n)
    (h : i ∈ sweep g n work) (edge : j ∈ children g i) : j ∈ sweep g n work := by
  induction n generalizing work with
  | zero => omega
  | succ n ih =>
    rw [sweep] at h ⊢
    by_cases last : i = n
    · subst n
      have mem := outside ord (Nat.le_refl i) h
      split at mem
      · rename_i known
        rw [if_pos known]
        exact retains (List.mem_append_left _ edge) _
      contradiction
    exact ih (by omega) h

theorem member {g roots i} (ord : Ordered g) :
    i ∈ keys g roots ↔ Reaches g roots i := by
  constructor
  · exact precise (fun _ h => .initial h) g.length i
  intro path
  induction path with
  | initial first => exact retains first _
  | edge _ edge ih =>
    apply closed ord _ ih edge
    unfold children at edge
    split at edge
    · contradiction
    exact (List.getElem?_eq_some_iff.mp ‹_›).choose

theorem bounded {g roots i} (ord : Ordered g) (valid : ∀ j ∈ roots, j < g.length)
    (path : Reaches g roots i) : i < g.length := by
  induction path with
  | initial first => exact valid _ first
  | edge _ edge ih => exact Nat.lt_trans (order ord edge) ih

end DirectCalls
