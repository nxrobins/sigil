import ExpressionCompiler.Evidence

namespace ExpressionInterpreter
open Expressions Expressions.Air
open BufferCore (word)

-- Represent the absolute value of the input by a nonpositive word.
-- Positive 2^63 is never required to fit in an i64.
def negative (n : Nat) : Word := BitVec.ofInt 64 (-↑n)

theorem magnitude (w : Word) :
    (if w.toInt > 0 then 0#64 - w else w) = negative w.toInt.natAbs := by
  unfold negative
  split
  · rw [BitVec.zero_sub,show -(↑w.toInt.natAbs : Int) = -w.toInt by omega,
      BitVec.ofInt_neg,BitVec.ofInt_toInt]
  rw [show -(↑w.toInt.natAbs : Int) = w.toInt by omega,BitVec.ofInt_toInt]

theorem range {n : Nat} (h : n ≤ 2^63) : (negative n).toInt = -↑n := by
  exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)

theorem div10 {n : Nat} (h : n ≤ 2^63) :
    (negative n).sdiv 10 = negative (n/10) := by
  apply BitVec.toInt_inj.mp
  rw [BitVec.toInt_sdiv,range h,show (10 : Word).toInt = 10 from rfl,Int.neg_tdiv,
    show (↑n : Int).tdiv 10 = ↑(n/10) from (Int.ofNat_tdiv n 10).symm]
  exact (BitVec.toInt_ofInt _).symm

theorem rem10 {n : Nat} (h : n ≤ 2^63) :
    (negative n).srem 10 = negative (n%10) := by
  apply BitVec.toInt_inj.mp
  rw [BitVec.toInt_srem,range h,show (10 : Word).toInt = 10 from rfl,Int.neg_tmod,
    show (↑n : Int).tmod 10 = ↑(n%10) from (Int.ofNat_tmod n 10).symm,range (by omega)]

theorem digit {n : Nat} (h : n ≤ 2^63) :
    UInt8.ofNat (48#64 - (negative n).srem 10).toNat =
      UInt8.ofBitVec (BitVec.ofNat 8 (48+n%10)) := by
  rw [rem10 h,negative,BitVec.ofInt_neg,BitVec.ofInt_natCast,BitVec.sub_eq_add_neg,
    BitVec.neg_neg,←BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rfl

theorem signed_ops {n : Nat} (h : n ≤ 2^63) :
    Extra.eval (negative n) 10 .divS = some (negative (n/10)) ∧
    Extra.eval (negative n) 10 .remS = some (negative (n%10)) := by
  have hz : (10 : Word) ≠ 0 := by decide
  have hn : (10 : Word) ≠ -1 := by decide
  have guard : ¬((10 : Word) = 0 ∨ negative n = BitVec.ofNat 64 (2^63) ∧ (10 : Word) = -1) :=
    fun h => h.elim hz (fun p => hn p.2)
  rw [Extra.eval,Extra.eval,if_neg guard,if_neg hz,div10 h,rem10 h]
  exact ⟨rfl,rfl⟩

theorem store_digit {n : Nat} (h : n ≤ 2^63) :
    UInt8.ofNat (48#64 - negative (n%10)).toNat =
      UInt8.ofBitVec (BitVec.ofNat 8 (48+n%10)) := by
  rw [←rem10 h]
  exact digit h

theorem mask_byte (w : Word) : (w &&& 255).toNat = w.toNat % 256 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod w.toNat 8

theorem octet_store (w : Word) {i : Nat} (h : i ≤ 56) :
    UInt8.ofNat ((w.sshiftRight i) &&& 255).toNat = UInt8.ofBitVec (octet w i) := by
  have eq : (w.sshiftRight i).setWidth 8 = w.extractLsb' i 8 := by
    ext k hk
    rw [BitVec.getElem_setWidth,BitVec.getElem_extractLsb',BitVec.getLsbD_sshiftRight]
    simp [show i+k < 64 by omega,show ¬64 ≤ k by omega]
  apply UInt8.toBitVec_inj.mp
  rw [UInt8.toBitVec_ofNat',mask_byte,show (w.sshiftRight i).toNat % 256 =
    ((w.sshiftRight i).setWidth 8).toNat from (BitVec.toNat_setWidth 8 (w.sshiftRight i)).symm,
    BitVec.ofNat_toNat,eq]
  rfl

end ExpressionInterpreter
