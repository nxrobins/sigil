import CodecWasm.Representation

namespace CodecWasm
open Codec (Tool)
open Codec.Air

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem nonnegative {a : Nat} (h : a < 2^63) : (word a).msb = false := by
  rw [BitVec.msb_eq_false_iff_two_mul_lt,exactWord (by omega)]
  omega

theorem less {a b : Nat} (ha : a < 2^63) (hb : b < 2^63) :
    (word a).slt (word b) = decide (a < b) := by
  apply Bool.eq_iff_iff.mpr
  rw [BitVec.slt_iff_toInt_lt,BitVec.toInt_eq_toNat_of_msb (nonnegative ha),
    BitVec.toInt_eq_toNat_of_msb (nonnegative hb),exactWord (by omega),exactWord (by omega)]
  simp

theorem identical {a b : Nat} (ha : a < 2^63) (hb : b < 2^63) :
    (word a == word b) = decide (a = b) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,←BitVec.toNat_inj,exactWord (by omega),exactWord (by omega)]
  simp

theorem division {a b : Nat} (ha : a < 2^63) (hb : b < 2^63) (nz : b ≠ 0) :
    ¬(word b = 0 ∨ word a = word (2^63) ∧ word b = -1) ∧
    (word a).sdiv (word b) = word (a/b) := by
  constructor
  · rintro (zero|⟨x,_⟩)
    · have eq := congrArg BitVec.toNat zero
      rw [exactWord (by omega)] at eq
      exact nz eq
    have eq := congrArg BitVec.toNat x
    rw [exactWord (by omega),exactWord (by decide)] at eq
    omega
  rw [BitVec.sdiv_eq,nonnegative ha,nonnegative hb]
  change word a / word b = word (a/b)
  have le := Nat.div_le_self a b
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv,exactWord (by omega),exactWord (by omega),exactWord (by omega)]

theorem minus {a b : Nat} (ha : a < 2^63) (hb : b ≤ a) : word a - word b = word (a-b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub,exactWord (by omega),exactWord (by omega),exactWord (by omega)]
  rw [show 2^64-b+a = a-b+2^64 by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

theorem arithmetic {o a b c} (h : compute o a b = some c) (f p r w) :
    action f (ins o) p r [.i64 (word b),.i64 (word a)] w =
      .live p r [value o.type c] w := by
  have ok : a < 2^63 ∧ b < 2^63 := by
    by_cases small : a < 2^63 ∧ b < 2^63
    · exact small
    simp [compute,guard,small] at h
    contradiction
  cases o <;> simp [compute,guard,ok] at h
  all_goals try (split at h <;> first | contradiction | injection h with h)
  · subst c
    simp [ins,action,value,Binary.type,word,BitVec.ofNat_add]
  · subst c
    simp [ins,action,value,Binary.type,word,BitVec.ofNat_mul]
  case div =>
    rename_i nz
    subst c
    obtain ⟨safe,res⟩ := division ok.1 ok.2 nz
    simp only [ins,action,if_neg safe,res]
    rfl
  case sub =>
    rename_i le
    subst c
    simp [ins,action,minus ok.1 le,value,Binary.type]
  all_goals
    subst c
    simp only [ins,action,less ok.1 ok.2,less ok.2 ok.1,identical ok.1 ok.2,bit,value,Binary.type,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
    repeat' first | rfl | omega | contradiction | split

end CodecWasm
