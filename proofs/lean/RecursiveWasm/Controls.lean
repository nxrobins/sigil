import RecursiveWasm.Evidence

namespace RecursiveWasm
open CodecWasm
open RecursiveCalls hiding word
open DirectCalls

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

open Codec (Bytes Byte)

def swapped : Module := ⟨fromAIR.odd,fromAIR.even,fromAIR.main⟩
def duplicated : Module := ⟨fromAIR.even,fromAIR.even,fromAIR.main⟩
def noDebit : Module :=
  {fromAIR with main := lower mainFn 2}

theorem false_variants :
    valid swapped = true ∧ valid duplicated = true ∧ valid noDebit = true ∧
    canonical (encode swapped) = some swapped ∧
    canonical (encode duplicated) = some duplicated ∧
    canonical (encode noDebit) = some noDebit := by decide +kernel

theorem stale :
    inspect expected (encode swapped) = none ∧
    inspect expected (encode duplicated) = none ∧
    inspect expected (encode noDebit) = none ∧
    inspect (expected.set 10 (mainFn.words 2)) (encode fromAIR) = none := by
  decide +kernel

theorem shapes :
    effect [] [.i64] (.call 10) = none ∧
    effect [] [.i32] (.call 9) = none ∧
    effect [] [.i64] (.call 0) = none ∧
    effect [] [.i32] (.call 4) = none ∧
    canonical (encode fromAIR ++ [0]) = none ∧
    canonical ((encode fromAIR).take 527) = none := by decide +kernel

theorem unpaid_gap :
    expose (install [0]) 1 (evaluate fromAIR [0] 0 42).1 = none ∧
    expose (install [0]) 1 (evaluate noDebit [0] 0 42).1 = some [0] ∧
    expose (install [0]) 1 (evaluate swapped [0] 1 42).1 = some [] ∧
    expose (install [0]) 1 (evaluate fromAIR [0] 1 42).1 = some [0] := by
  decide +kernel

theorem earliest :
    researchOutput expected (encode fromAIR) [] 0 15 = none ∧
    researchOutput expected (encode fromAIR) [] 0 16 = some [] ∧
    researchOutput expected (encode fromAIR) [2] 2 84 = none ∧
    researchOutput expected (encode fromAIR) [2] 3 83 = none ∧
    researchOutput expected (encode fromAIR) [2] 3 84 = some [2] ∧
    researchOutput expected (encode fromAIR) [1] 2 63 = some [] ∧
    researchOutput expected (encode swapped) [2] 3 84 = none := by
  simp only [visibility]
  decide +kernel

theorem cuts_on_first :
    (evaluate fromAIR [0] 1 20).2 = beforePay 0 ∧
    (evaluate fromAIR [0] 1 21).2 = beforePay 0 ++ [(1,.paid)] ∧
    (evaluate fromAIR [0] 1 22).2 = beforePay 0 ++ [(1,.paid),(1,.quiet)] ∧
    (evaluate fromAIR [0] 1 23).2 = paidTape 0 ∧
    (evaluate fromAIR [0] 0 23).2 = zeroTape 0 := by decide +kernel

end RecursiveWasm
