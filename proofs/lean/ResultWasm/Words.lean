import ResultWasm.Evidence
namespace ResultWasm
open Fallible
open Functional.Wasm (Bytes Kind Signature)
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

-- Interpret the restricted numeric steps at their actual Wasm widths.
-- Overflow outside the proved fragment is not a new guest trap.
abbrev wide (x : Nat) := BitVec.ofNat 64 x

theorem exact64 {x} (h : x < 2^64) : (wide x).toNat = x := Nat.mod_eq_of_lt h

theorem signed_order {x y : Nat} (a : x < 2^63) (b : y < 2^63) :
    (wide x).slt (wide y) = decide (x < y) := by
  apply Bool.eq_iff_iff.mpr
  rw [BitVec.slt_iff_toInt_lt,
    BitVec.toInt_eq_toNat_of_lt (by rw [exact64 (by omega)]; omega),
    BitVec.toInt_eq_toNat_of_lt (by rw [exact64 (by omega)]; omega),
    exact64 (by omega),exact64 (by omega)]
  simp

theorem eq32 {x y : Nat} (a : x < 2^32) (b : y < 2^32) :
    (BitVec.ofNat 32 x == BitVec.ofNat 32 y) = decide (x = y) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b]
  simp

theorem conversions {x : Nat} (a : x < 2^32) :
    ((wide x).truncate 32).toNat = x ∧ ((BitVec.ofNat 32 x).zeroExtend 64).toNat = x := by
  have h : x < 2^64 := by omega
  simp [BitVec.truncate,BitVec.zeroExtend,BitVec.toNat_setWidth,wide,
    Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt h]

theorem store8 {x : Nat} (a : x < 2^64) : ((wide x).truncate 8).toNat = x%256 := by
  rw [BitVec.truncate,BitVec.toNat_setWidth,exact64 a]

theorem plus64 {x y : Nat} (ok : x+y < 2^64) :
    (wide x + wide y).toNat = x+y := by
  rw [BitVec.toNat_add,exact64 (by omega),exact64 (by omega),Nat.mod_eq_of_lt ok]

theorem times64 {x y : Nat} (ok : scaled x y < 2^64) :
    (wide x * wide y).toNat = scaled x y := by
  rw [scaled_exact] at ok ⊢
  rw [wide,wide,← BitVec.ofNat_mul]
  exact exact64 ok

theorem minus64 {x y : Nat} (a : x < 2^64) (b : y ≤ x) :
    (wide x - wide y).toNat = x-y := by
  rw [BitVec.toNat_sub,exact64 a,exact64 (by omega)]
  omega

def numeric : Atom → List Nat → Option (List Nat)
  | .add,y::x::s => some ((wide x + wide y).toNat::s)
  | .sub,y::x::s => some ((wide x - wide y).toNat::s)
  | .mul,y::x::s => some ((wide x * wide y).toNat::s)
  | .lt,y::x::s => some (((wide x).slt (wide y)).toNat::s)
  | .gt,y::x::s => some (((wide y).slt (wide x)).toNat::s)
  | .eq32,y::x::s => some ((BitVec.ofNat 32 x == BitVec.ofNat 32 y).toNat::s)
  | .eqz,x::s => some ((BitVec.ofNat 32 x == BitVec.ofNat 32 0).toNat::s)
  | .wrap,x::s => some (((wide x).truncate 32).toNat::s)
  | .extend,x::s => some (((BitVec.ofNat 32 x).zeroExtend 64).toNat::s)
  | _,_ => none

theorem Step.numeric_stack {o v xs i k l r s rest a e t out}
    (step : Step o v xs (.live ⟨.step i k,l,r,s⟩ rest a) e t)
    (evaluated : numeric i s = some out) :
    e = .quiet ∧ t = .live ⟨k,l,r,out⟩ rest a := by
  cases step with
  | intro eq ok =>
    unfold numeric at evaluated
    split at evaluated <;> try contradiction
    all_goals
      simp only [propose,performAtom,move,Option.some.injEq,Proposal.mk.injEq] at eq
      obtain ⟨rfl,rfl,rfl⟩ := eq
      simp only [Allowed,List.forall_mem_cons,show (∀ p ∈ ([] : List Prop),p) ↔ True by simp, and_true] at ok
      have val := Option.some.inj evaluated
      rw [← val]
      constructor
      · rfl
    all_goals first
      | rw [plus64 ok]
      | rw [minus64 ok.1 ok.2]
      | rw [times64 ok]
      | rw [signed_order ok.1 ok.2]
      | rw [signed_order ok.2 ok.1]
      | rw [eq32 ok.1 ok.2]
      | rw [eq32 ok (by decide)]
      | rw [(conversions ok).1]
      | rw [(conversions ok).2]

end ResultWasm
