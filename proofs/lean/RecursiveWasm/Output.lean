import RecursiveWasm.Safety

namespace RecursiveWasm
open CodecWasm
open RecursiveCalls hiding word
open DirectCalls

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

open Codec (Byte Bytes)

def expose (page : Page) (n : Nat) : State → Option Bytes
  | .done w _ =>
    let a := w.toNat / 2^32
    let k := w.toNat % 2^32
    if w.toNat < 2^63 ∧ a = 1024 ∧ k ≤ n ∧ a+k ≤ 65536 then
      some ((List.range k).map fun i => page (a+i))
    else none
  | _ => none

theorem completed (xs : Bytes) (b) :
    expose (install xs) xs.length (outcome xs b) =
      if cost xs ≤ b then some (payload xs) else none := by
  cases xs with
  | nil => rw [cost,if_pos (Nat.zero_le _)]; rfl
  | cons x xs =>
    rw [outcome,cost]
    by_cases low : b ≤ x.val
    · rw [if_pos low,if_neg (by omega)]
      rfl
    rw [if_neg low,if_pos (by omega),RecursiveCalls.payload,flag]
    split <;> rfl

theorem output {xs : Bytes} (bound : xs.length ≤ 4096) (b n) :
    expose (install xs) xs.length (evaluate fromAIR xs b n).1 =
      if time xs b ≤ n ∧ cost xs ≤ b then some (payload xs) else none := by
  by_cases done : time xs b ≤ n
  · rw [exact_end bound done]
    simp [completed,done]
  have live := (cut xs b n bound).2.1.mpr (Nat.lt_of_not_ge done)
  change Running (evaluate fromAIR xs b n).1 at live
  rw [if_neg (fun h => done h.1)]
  cases eq : (evaluate fromAIR xs b n).1 <;> rw [eq] at live <;> first | rfl | exact live.elim

theorem peak : time ([255] : Bytes) 256 = 5397 ∧
    (257,Event.quiet) ∈ schedule ([255] : Bytes) 256 := by
  have reached (i d x) : (d+x,Event.quiet) ∈ won i d x := by
    induction x generalizing d i with
    | zero => exact List.mem_cons_self
    | succ x ih =>
      rw [won,show d+(x+1) = d+1+x by omega]
      exact List.mem_append_left _ (List.mem_append_right _ (ih _ _))
  refine ⟨rfl,?_⟩
  change (257,Event.quiet) ∈ goodTape 255
  exact List.mem_append_left _ (List.mem_append_right _ (reached 0 2 255))

end RecursiveWasm
