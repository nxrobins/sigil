import DirectCalls.Nesting

namespace RecursiveCalls
open Codec.Air
open DirectCalls

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

-- The graph may contain arbitrary cycles. A rank belongs to a call
-- (function, argument), never just a function or a source-order index.
abbrev Ranks := List (List Nat)

def rankAt (r : Ranks) (i x : Nat) := r[i]?.bind (·[x]?)

def smaller (g : Graph) (r : Ranks) (bound : Nat) : Oracle := fun i x => do
  let k ← rankAt r i x
  if k < bound then lookup g i x else none

theorem descent {g r n i x a} :
    smaller g r n i x = some a ↔
    (∃ k, rankAt r i x = some k ∧ k < n) ∧ lookup g i x = some a := by
  unfold smaller
  cases h : rankAt r i x with
  | none => simp
  | some k => by_cases lt : k < n <;> simp [lt]

def rowOK (g : Graph) (r : Ranks) (i : Nat) (d : Definition) (x : Nat) : Bool :=
  match rankAt r i x with
  | none => false
  | some k => decide (k < 4096) && checkRow (smaller g r k) d x

def nodeOK (g : Graph) (r : Ranks) (i : Nat) : Bool :=
  match g[i]?,r[i]? with
  | some d,some ks =>
    shape d.code g.length &&
    decide (0 < d.spec.rows.length ∧ d.spec.rows.length ≤ 256 ∧
      ks.length = d.spec.rows.length) &&
    (List.range d.spec.rows.length).all (rowOK g r i d)
  | _,_ => false

def certify (g : Graph) (r : Ranks) :=
  decide (0 < g.length ∧ g.length ≤ 256 ∧ g.length = r.length) &&
  (List.range g.length).all (nodeOK g r)

theorem node {g r} (h : certify g r = true) {i d} (atId : g[i]? = some d) :
    shape d.code g.length = true ∧
    ∀ x, x < d.spec.rows.length → rowOK g r i d x = true := by
  have ix := (List.getElem?_eq_some_iff.mp atId).choose
  have p := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 i (List.mem_range.mpr ix)
  unfold nodeOK at p
  rw [atId] at p
  cases e : r[i]? <;> rw [e] at p
  · contradiction
  simp only [Bool.and_eq_true] at p
  exact ⟨p.1.1,fun x hx => List.all_eq_true.mp p.2 x (List.mem_range.mpr hx)⟩

theorem verified {g r} (h : certify g r = true) {i x a} (row : lookup g i x = some a) :
    ∃ d k, g[i]? = some d ∧ x < d.spec.rows.length ∧ rankAt r i x = some k ∧
      k < 4096 ∧ a.value < 2^63 ∧ a.events.length ≤ 4096 ∧
      Checked (smaller g r k) (body d.code x) a := by
  obtain ⟨d,atId,hit⟩ := Option.bind_eq_some_iff.mp row
  have hx : x < d.spec.rows.length := (List.getElem?_eq_some_iff.mp hit).choose
  have p := (node h atId).2 x hx
  unfold rowOK at p
  split at p
  · contradiction
  rename_i k hk
  change d.spec.lookup x = some a at hit
  simp only [checkRow,hit,Bool.and_eq_true,decide_eq_true_eq] at p
  exact ⟨d,k,atId,hx,hk,p.1,p.2.1.1,p.2.1.2,derivation p.2.2⟩

-- A depth cutoff is an explicit fault. The executable uses no ranks,
-- answers or traces. Only domain lengths and bodies are operational.
def executeGroup (g : Graph) : Nat → Runner
  | 0 => fun _ _ _ => .fault
  | n+1 => fun i x s =>
    match g[i]? with
    | none => .fault
    | some d => activate (executeGroup g n) d x s

theorem invalid {g i x} (missing : lookup g i x = none) (n s) :
    executeGroup g n i x s = .fault := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold executeGroup
    split
    · rfl
    rename_i d atId
    simp [lookup,atId,Contract.lookup] at missing
    rw [activate,if_neg (Nat.not_lt.mpr missing)]
end RecursiveCalls
