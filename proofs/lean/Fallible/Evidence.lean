import Fallible.Mismatch

namespace Fallible

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def image (o : Order) (v : Version) : Rows :=
  [typedWords o,typedWords o,airWords o .a0 (tests v),airWords o .a1 (tests v),
    airWords o .a2 (tests v)]

-- A selector for a two-image grammar per order. Exact comparison includes
-- every block, operand and terminator, even unreachable fall-through.
def recognizes (o v) (raw : Rows) := decide (raw = image o v)

theorem orders (v w) : image .libraryFirst v ≠ image .toolFirst w := by
  intro eq
  have bad := congrArg (fun q : Rows => q.head?.bind (·[3]?)) eq
  exact (by decide : (some 0 : Option Nat) ≠ some 1) bad

theorem different (o) : image o .actual ≠ image o .aligned := by
  cases o <;> decide +kernel

def select (o : Order) (raw : Rows) : Option Version :=
  if recognizes o .actual raw then some .actual else
  if recognizes o .aligned raw then some .aligned else none

theorem selects {o raw v} : select o raw = some v ↔ raw = image o v := by
  cases v <;> simp only [select,recognizes,decide_eq_true_eq] <;> split
  · simp_all
  · split <;> simp_all
  · rename_i h
    rw [h]
    simp [different]
  · split <;> simp_all

theorem unique {o u v w raw} (h : select o raw = some v) (g : select u raw = some w) :
    o = u ∧ v = w := by
  have eq := (selects.mp h).symm.trans (selects.mp g)
  have same : o = u := by
    cases o <;> cases u <;> first | rfl | exact (orders _ _ eq).elim | exact (orders _ _ eq.symm).elim
  subst u
  exact ⟨rfl,Option.some.inj (h.symm.trans g)⟩

-- Admission to this theorem only. saved is the pinned dependency record of
-- a previous check. It cannot substitute for a fresh semantic check.
def dependencies (o : Order) (v : Version) : Dependencies :=
  ⟨image o v,polyId,wordId,(tests v).layout,1,1,1⟩

def verifies (o : Order) (raw : Rows) (saved : Dependencies) : Bool :=
  match select o raw with
  | none => false
  | some v => reusable saved (dependencies o v)

theorem verified_iff {o raw saved} :
    verifies o raw saved = true ↔ raw = image o .aligned ∧ saved = dependencies o .aligned := by
  constructor
  · intro h
    unfold verifies at h
    split at h
    · contradiction
    · rename_i v hv
      obtain ⟨same,_,ok⟩ := same_dependencies h
      have he := equivalent_layout (tests v) |>.mp (layout_iff.mpr ok)
      cases v with
      | actual => contradiction
      | aligned => exact ⟨selects.mp hv,same⟩
  · rintro ⟨rfl,rfl⟩
    have hs : select o (image o .aligned) = some .aligned := selects.mpr rfl
    rw [verifies,hs]
    simp [reusable,dependencies,specializes]
    rfl

theorem fail_closed {o raw saved} (h : recognizes o .actual raw = true) :
    verifies o raw saved = false := by
  have x : raw = image o .actual := of_decide_eq_true h
  exact Bool.eq_false_iff.mpr fun ok => different o (x.symm.trans (verified_iff.mp ok).1)

-- T/D are equal in this fragment. A0, A1 and A2 use the same operational
-- requests after the checked expansion of allocations and call charges.
inductive Stage where
  | typed | desugared | air (l : Level)

def denote (o : Order) (raw : Rows) (s : Stage) (xs : Input) : Option Answer :=
  if xs.length > 4096 then none else
    (select o raw).bind fun v =>
      match s with
      | .typed | .desugared => some (encodeAnswer xs (typedRun xs))
      | .air _ => run (tests v) xs

theorem positive {o raw saved} (h : verifies o raw saved = true) (s xs) (small : xs.length ≤ 4096) :
    denote o raw s xs = some (encodeAnswer xs (typedRun xs)) ∧
    (typedRun xs).output = requested xs := by
  have selected := selects.mpr (verified_iff.mp h).1
  rw [denote,if_neg (by omega),selected]
  refine ⟨?_,typed_contract xs⟩
  cases s <;> first | rfl | exact preserved xs

structure Counterexample (o : Order) (raw : Rows) : Prop where
  captured : raw = image o .actual
  rejected : ∀ saved, verifies o raw saved = false
  typed : ∀ xs : Input, xs.length ≤ 4096 →
    denote o raw .typed xs = some (encodeAnswer xs (typedRun xs)) ∧
    denote o raw .desugared xs = some (encodeAnswer xs (typedRun xs)) ∧
    (typedRun xs).output = requested xs
  executed : ∀ l (xs : Input), xs.length ≤ 4096 →
    denote o raw (.air l) xs = some (encodeAnswer xs (predict .actual xs))
  mismatch : ∀ l (xs : Input), 2 ≤ xs.length → xs.length ≤ 4096 →
    denote o raw (.air l) xs ≠ denote o raw .typed xs
  budgets : ∀ xs b m out, 2 ≤ List.length xs → xs.length ≤ 4096 →
    visible (predict .actual xs) b m = some out → out ≠ requested xs
  returns : ∀ xs, visible (predict .actual xs) 7 36 = some (predict .actual xs).output

theorem negative {o raw} (h : recognizes o .actual raw = true) : Counterexample o raw := by
  have cap : raw = image o .actual := of_decide_eq_true h
  have sel := selects.mpr cap
  refine ⟨cap,fun _ => fail_closed h,?_,?_,?_,?_,?_⟩
  · intro xs small
    simp [denote,sel,Nat.not_lt.mpr small,typed_contract]
  · intro l xs small
    rw [denote,if_neg (by omega),sel]
    exact execute .actual xs
  · intro l xs long small
    rw [denote,if_neg (by omega),sel,denote,if_neg (by omega),sel]
    exact no_refinement long
  · intro xs b m out long _ ok
    exact differs_on_return long ok
  intro xs
  rw [supply,if_pos ⟨(maxima xs).1,(maxima xs).2.1⟩]

end Fallible
