import ExpressionCompiler.Declarations

namespace ExpressionCompiler
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase start assign finish Legal Protected Exit word base)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem low_field {n : Nat} (h : n ≤ 65536) :
    UInt8.ofNat ((128 : Word) + (word n &&& 127)).toNat =
      UInt8.ofBitVec (low n) := by
  have e := stored (word n)
  rw [firstByte,value h] at e
  exact e

theorem high_field {n : Nat} (h : n ≤ 65536) :
    UInt8.ofNat ((word n).sshiftRight ((7 : Word).toNat % 64)).toNat =
      UInt8.ofBitVec (high n) := by
  have msb : (word n).msb = false := BitVec.msb_eq_false_iff_two_mul_lt.mpr
    (by rw [value h];omega)
  rw [BitVec.toNat_sshiftRight,msb,if_neg (by decide),value h,Nat.shiftRight_eq_div_pow]
  rfl

def fields (n : Nat) : Bytes :=
  [low (n+2+3),high (n+2+3),1,low (n+2),high (n+2),0]

def prefixBytes (n : Nat) : Bytes := declarations ++ fields n

theorem framed_as (ys : Bytes) : frame ys = prefixBytes ys.length ++ (ys ++ [11]) := by
  unfold frame prefixBytes fields; simp only [List.append_assoc]

theorem offset {p n : Nat} :
    word (p+36+n) - word p - 34 = word (n+2) := by
  rw [show p+36+n = p+(n+2+34) by omega,←plus,BitVec.add_comm (word p),BitVec.add_sub_cancel,
    ←plus,show word 34 = 34 from rfl,BitVec.add_sub_cancel]

theorem result_length {p n : Nat} :
    word (p+36+n) + 1 - word p = word (n+37) := by
  rw [show word (p+36+n) + 1 = word (p+36+n+1) from plus _ 1,
    show p+36+n+1 = p+(n+37) by omega,←plus,BitVec.add_comm (word p),BitVec.add_sub_cancel]

theorem header_addr {w : World} {p n} (lo : w.heap.floor = p) (limit : w.heap.top ≤ 65536)
    (fits : p+36+n < w.heap.top) (j : Nat) (small : j < 36) :
    (word p + word j).toNat = p+j ∧ w.heap.writable (p+j) := by
  rw [plus,value (by omega),Heap.writable,lo]
  omega

end ExpressionCompiler
