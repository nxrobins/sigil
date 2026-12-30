import ExpressionInterpreter.Read

namespace ExpressionInterpreter
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase start assign finish Legal Protected Exit word base)
open ExpressionCompiler (region region_append region_preserve region_write extract live
  finishWord value lt ge plus previous less equal collect collected_literal fromRight
  shr BadHead classify broken step_drop next_token no_fault denied_heap replayHeap)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def count (n : Nat) := (Nat.toDigits 10 n).length

def width (n : Nat) := if n = 0 then 0 else count n

def high (n : Nat) : Bytes := if n = 0 then [] else octets n.repr

def ascii (n : Nat) := BitVec.ofNat 8 (48+n%10)

theorem decimal (n : Nat) :
    count n = width (n/10)+1 ∧ octets n.repr = high (n/10) ++ [ascii n] := by
  unfold count width high ascii
  rw [Nat.repr_eq_ofList_toDigits (n := n)]
  by_cases lo : n < 10
  · rw [if_pos (by omega),if_pos (by omega),Nat.toDigits_of_lt_base lo,
      decimal_byte n lo,Nat.mod_eq_of_lt lo]
    exact ⟨rfl,rfl⟩
  rw [if_neg (by omega),if_neg (by omega),Nat.toDigits_of_base_le (by decide : 1 < 10)
    (by omega : 10 ≤ n),String.ofList_append,joined,decimal_byte _ (by omega),
    Nat.repr_eq_ofList_toDigits,List.length_append]
  exact ⟨rfl,rfl⟩

-- Once a single root has been established, the reserved error byte
-- may be overwritten by the sign of a twenty-character result.
structure Line (xs : Array UInt8) (h : Heap) (p : Nat) (ys : Bytes) : Prop where
  page : bottom xs ≤ 65536
  floor : h.floor = ptr xs
  limit : bottom xs ≤ h.top
  stop : p + ys.length = bottom xs
  data : region h p ys

theorem blank {xs h a} (z : Stack xs h a) : Line xs h (bottom xs) [] :=
  ⟨by have := z.page;omega,z.floor,by rw [z.limit];omega,rfl,by simp [region]⟩

theorem Line.write {xs h p ys} (z : Line xs h (p+1) ys) (lo : ptr xs ≤ p) :
    (word p).toNat = p ∧ h.writable p := by
  have := z.stop
  refine ⟨value (by have := z.page;omega),?_⟩
  rw [Heap.writable,z.floor]
  have := z.limit;omega

theorem Line.prepend {xs h p ys} (z : Line xs h (p+1) ys) (lo : ptr xs ≤ p) (x : Byte) :
    Line xs (h.write p (UInt8.ofBitVec x)) p (x::ys) := by
  refine ⟨z.page,z.floor,z.limit,by rw [List.length_cons];have := z.stop;omega,?_⟩
  exact region_append (a := [x]) (region_write (by unfold ptr at lo;omega) (z.write lo).2.2)
    (region_preserve (q := p) z.data (.inl (Nat.lt_succ_self p)))

theorem signed_line (x : Word) :
    (if x.toInt < 0 then 45::(octets x.toInt.natAbs.repr ++ [10])
      else octets x.toInt.natAbs.repr ++ [10]) = line x := by
  have hz : (if x.toInt > 0 then -x.toInt else x.toInt) = -↑x.toInt.natAbs := by
    split <;> omega
  have h := rendered x
  simp only [render,hz,digits_ok (positions x).2,Option.bind_eq_bind,Option.bind_some] at h
  exact Option.some.inj h

theorem sign_bit (x : Word) (a b : Nat) :
    (if (if x.slt 0 then (1 : Word) else 0) = 0 then b else a) =
    (if x.toInt < 0 then a else b) := by
  simp [BitVec.slt_iff_toInt_lt];split <;> split <;> first | rfl | omega

end ExpressionInterpreter
