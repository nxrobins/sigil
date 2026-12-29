import ExpressionCompiler.Path

namespace ExpressionCompiler
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase start assign finish Legal Protected Exit word base)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def collect : Bytes → BitVec 64
  | [] => 0#64
  | x::xs => collect xs * 256 + word x.toNat

theorem join (x : BitVec n) (y : Byte) :
    word (x ++ y).toNat = word x.toNat * 256 + word y.toNat := by
  rw [BitVec.toNat_append,←Nat.shiftLeft_add_eq_or_of_lt y.isLt,Nat.shiftLeft_eq,
    word,BitVec.ofNat_add,BitVec.ofNat_mul]
  rfl

theorem collected (a b c d e f g h : Byte) :
    collect [a,b,c,d,e,f,g,h] = word8 a b c d e f g h := by
  have q : word (word8 a b c d e f g h).toNat = word8 a b c d e f g h := by
    rw [word,BitVec.ofNat_toNat]; rfl
  conv => rhs; rw [←q]
  simp only [word8,collect,join,BitVec.zero_mul,BitVec.zero_add]

theorem collected_literal (w : Word) : collect (little w) = w := by
  rw [little,collected,unpack]

theorem shr (w : Word) (i j : Nat) :
    (w.sshiftRight i).sshiftRight j = w.sshiftRight (i+j) := by
  ext k hk
  rw [BitVec.getElem_sshiftRight,BitVec.getElem_sshiftRight,BitVec.msb_sshiftRight]
  split
  · rw [BitVec.getElem_sshiftRight,Nat.add_assoc]
  · rw [dif_neg (by omega)]

def firstByte (w : Word) : Byte := BitVec.ofNat 8 (128 + (w.toNat % 128))

theorem mask (w : Word) : (w &&& 127).toNat = w.toNat % 128 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod w.toNat 7

theorem stored (w : Word) :
    UInt8.ofNat (128#64 + (w &&& 127)).toNat = UInt8.ofBitVec (firstByte w) := by
  apply UInt8.toBitVec_inj.mp
  rw [UInt8.toBitVec_ofNat',BitVec.toNat_add,mask,Nat.mod_eq_of_lt]
  · rfl
  change 128 + w.toNat % 128 < 2^64
  omega

theorem first_group (w : Word) {i : Nat} (h : i ≤ 56) :
    firstByte (w.sshiftRight i) = group w i := by
  have eq : (w.sshiftRight i).setWidth 7 = w.extractLsb' i 7 := by
    ext k hk
    rw [BitVec.getElem_setWidth,BitVec.getElem_extractLsb',BitVec.getLsbD_sshiftRight]
    simp [show i+k < 64 by omega,show ¬64 ≤ k by omega]
  rw [firstByte,group,←eq,BitVec.toNat_eq,BitVec.toNat_append,
    ←Nat.shiftLeft_add_eq_or_of_lt (BitVec.isLt _),BitVec.toNat_setWidth,
    BitVec.toNat_ofNat]
  change (128 + (w.sshiftRight i).toNat % 128) % 256 =
    128 + (w.sshiftRight i).toNat % 128
  omega

theorem last_group (w : Word) :
    UInt8.ofNat ((w.sshiftRight 63) &&& 127).toNat = UInt8.ofBitVec (signGroup w) := by
  have h : (w.extractLsb' 63 1).toNat = w.toNat / 2^63 % 2 := by
    rw [←Nat.shiftRight_eq_div_pow];rfl
  have lt := w.isLt
  have z : (0 : BitVec 1).toNat = 0 := rfl
  have eq : (w.sshiftRight 63).toNat % 128 =
      if w.extractLsb' 63 1 = 0 then 0 else 127 := by
    rw [BitVec.toNat_sshiftRight,BitVec.msb_eq_decide]
    simp only [decide_eq_true_eq,Nat.shiftRight_eq_div_pow,BitVec.toNat_eq,h,z]
    split <;> split <;> omega
  apply UInt8.toBitVec_inj.mp
  rw [UInt8.toBitVec_ofNat',mask,eq,signGroup]
  split <;> rfl

end ExpressionCompiler
