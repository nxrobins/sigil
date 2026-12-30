import ExpressionInterpreter.Bounds

namespace ExpressionInterpreter
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase start assign finish Legal Protected Exit word base)
open ExpressionCompiler (region region_append region_preserve region_write extract live
  finishWord value lt ge plus previous less equal collect collected_literal fromRight
  shr BadHead classify broken step_drop next_token no_fault denied_heap replayHeap)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def minimum := BitVec.ofNat 64 (2^63)

def chain : Nat → Bytes → Bytes
  | 0,tail => tail
  | n+1,tail => (Token.one .neg).bytes ++ chain n tail

theorem chain_length (n tail) : (chain n tail).length = n + tail.length := by
  induction n with
  | zero => simp [chain]
  | succ n ih =>
    rw [chain,List.length_append,ih,show (Token.one .neg).bytes.length = 1 from rfl]
    omega

-- Negation fixes the minimum word modulo 2^64. Thus the last
-- valid operation still leaves nineteen digits for the printer.
theorem chain_cost (n : Nat) (tail : Bytes) (c : Nat) (time : n ≤ c) :
    bill c (chain n tail) [minimum] = 19*n + bill (c-n) tail [minimum] ∧
    resume (chain n tail) [minimum] = resume tail [minimum] := by
  induction n generalizing c with
  | zero => simp [chain]
  | succ n ih =>
    cases c with
    | zero => omega
    | succ c =>
      have ok : evalOp [minimum] (.one .neg) = some [minimum] := by decide
      rw [chain,bill,head_ok,resume_more ok]
      dsimp only
      rw [ok,Nat.succ_sub_succ]
      obtain ⟨b,e⟩ := ih c (by omega)
      refine ⟨?_,e⟩
      change 19 + bill c (chain n tail) [minimum] = _
      rw [b];omega

def witness (n : Nat) (tail : Bytes) := (Token.lit minimum).bytes ++ chain n tail

theorem witness_cost (n : Nat) (tail : Bytes) :
    (witness n tail).length = 9+n+tail.length ∧
    fee (witness n tail) = 10 + (19*n + bill (8+tail.length) tail [minimum]) ∧
    interpret (witness n tail) = resume tail [minimum] := by
  have len : (witness n tail).length = 9+n+tail.length := by
    rw [witness,List.length_append,chain_length,show (Token.lit minimum).bytes.length = 9 from rfl]
    omega
  refine ⟨len,?_⟩
  rw [fee,len,show 9+n+tail.length = 8+tail.length+n+1 by omega,←original,witness,bill,head_ok,
    resume_more (show evalOp [] (.lit minimum) = some [minimum] from rfl)]
  have h := chain_cost n tail (8+tail.length+n) (by omega)
  rw [Nat.add_sub_cancel] at h
  exact ⟨congrArg (10+·) h.1,h.2⟩

theorem sharp :
    (witness 4087 []).length = 4096 ∧ fee (witness 4087 []) = 77692 ∧
    interpret (witness 4087 []) = line minimum ∧
    (witness 4086 [9]).length = 4096 ∧ fee (witness 4086 [9]) = 77654 ∧
    interpret (witness 4086 [9]) = bad := by
  obtain ⟨a,b,c⟩ := witness_cost 4087 []
  obtain ⟨d,e,f⟩ := witness_cost 4086 [9]
  refine ⟨a,?_,c,d,?_,f⟩
  · rw [b];decide +kernel
  rw [e];decide +kernel

end ExpressionInterpreter
