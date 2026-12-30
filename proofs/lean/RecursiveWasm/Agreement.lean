import RecursiveWasm.Events

namespace RecursiveWasm
open CodecWasm
open RecursiveCalls hiding word
open DirectCalls

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

open Codec (Bytes Byte)

-- Observe actual Wasm ticks, the stopped frame, residual credit and
-- packed return. No part of this projection consults AIR or the oracle.
def summarize (old : List Token) (result : State × Tape) : Observation :=
  let past := (result.2.filterMap callLog).reverse ++ old
  let action := match result.1 with
    | .done v b => Finish.ok v.toNat ⟨b,past⟩
    | .exhausted _ f =>
      match upcoming f with
      | some (id,x) => Finish.short id x ⟨0,past⟩
      | none => .fault
    | _ => .fault
  ⟨(result.2.filterMap readLog).head?,action⟩

def evaluate (m : Module) (xs : Bytes) (b n : Nat) :=
  steps m (install xs) n (start m xs.length b)

theorem exact_end {xs b n} (bound : List.length xs ≤ 4096) (enough : time xs b ≤ n) :
    evaluate fromAIR xs b n = (outcome xs b,schedule xs b) :=
  (execution xs b bound).late (terminal xs b) n (by rw [exact_time]; exact enough)

theorem paid_agreement {xs b n} (bound : List.length xs ≤ 4096) (enough : time xs b ≤ n)
    (past) :
    summarize past (evaluate fromAIR xs b n) = paidRun xs ⟨b,past⟩ := by
  rw [exact_end bound enough,summarize,ownership]
  cases xs with
  | nil => rfl
  | cons x xs =>
    by_cases low : b ≤ x.val
    · rw [outcome,schedule,if_pos low,if_pos low,failed_calls,RecursiveCalls.refused bound low]
      simp only [(diagnostic (xs.length+1) x.val b x.isLt low).1]
      rfl
    rw [outcome,schedule,if_neg low,if_neg low,complete_calls x xs]
    have ok := ((RecursiveCalls.audit bound ⟨b,past⟩).2.1 (promise (x::xs)).value
      (advance ⟨b,past⟩ (promise (x::xs)).events)).mpr ⟨Nat.lt_of_not_ge low,rfl,rfl⟩
    have projected (o : Observation) : o = ⟨o.read,o.outcome⟩ := rfl
    rw [projected (paidRun _ _),ok,(RecursiveCalls.audit bound _).1]
    have lt : offset + flag 0 x.val < 2^64 := Nat.lt_trans RecursiveCalls.word (by decide)
    simp only [word_eq lt,advance,invoice]
    rfl

theorem typed_agreement {raw l xs b n past result} (ok : exactImage raw = true)
    (source : denote raw l xs ⟨b,past⟩ = some result) (enough : time xs b ≤ n) :
    summarize past (evaluate fromAIR xs b n) = result := by
  obtain ⟨bound,eq⟩ := transfer ok source
  exact (paid_agreement bound enough past).trans eq

end RecursiveWasm
