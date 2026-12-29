import RecursiveCalls.Contract

namespace RecursiveCalls
open Codec.Air
open DirectCalls

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

open Codec (Bytes Byte)

-- Validate the actual packed return before exposing any bytes. No
-- allocation, writes or ambient heap are part of this input-only ABI.
def visible (xs : Bytes) : Finish → Option Bytes
  | .ok w _ =>
    let n := w % 2^32
    if w < 2^63 ∧ w / 2^32 = 1024 ∧ n ≤ xs.length then some (xs.take n) else none
  | _ => none

theorem unpack (xs : Bytes) (s) :
    visible xs (.ok (promise xs).value s) = some (payload xs) := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    by_cases h : x.val % 2 = 0 <;> simp [visible,promise,payload,flag,h,offset]

theorem audit {xs} (bound : List.length xs ≤ 4096) (s) :
    (paidRun xs s).read = readFirst xs ∧
    (∀ y t, (paidRun xs s).outcome = .ok y t ↔
      cost xs ≤ s.left ∧ y = (promise xs).value ∧ t = advance s (promise xs).events) ∧
    (s.left < cost xs → Refusal (promise xs).events s (paidRun xs s).outcome) := by
  rw [(all_stages bound s).2.2,predict]
  refine ⟨rfl,fun y t => ?_,fun low => ?_⟩
  · simp only [issue_iff,invoice]
  exact underfunded _ _ _ (by rw [invoice]; exact low)

theorem public_result {xs} (bound : List.length xs ≤ 4096) (s) :
    visible xs (paidRun xs s).outcome =
      if cost xs ≤ s.left then some (payload xs) else none := by
  split
  · rename_i enough
    rw [((audit bound s).2.1 _ _).mpr ⟨enough,rfl,rfl⟩,unpack]
  obtain ⟨_,_,_,_,_,_,short⟩ := (audit bound s).2.2 (by omega)
  rw [short]
  rfl

-- This particular recursion is a single descending chain. Identify
-- the exact failed call, even when no debit was affordable at entry.
def pending (i x : Nat) : Nat → List Token
  | 0 => []
  | b+1 => .enter i x :: pending (1-i) (x-1) b

theorem short_chain (i x b : Nat) (hi : i < 2) (low : b ≤ x) (past tail k) :
    play (.enter i x :: (chain i x ++ tail)) ⟨b,past⟩ k =
      .short ((i+b)%2) (x-b) ⟨0,(pending i x b).reverse ++ past⟩ := by
  induction b generalizing i x past tail with
  | zero =>
    simp [pending,play,debit,Nat.mod_eq_of_lt hi]
  | succ b ih =>
    cases x with
    | zero => omega
    | succ x =>
      rw [play]
      simp only [debit,chain,List.append_assoc,List.cons_append]
      rw [ih (1-i) x (by omega) (by omega)]
      have id : (1-i+b)%2 = (i+(b+1))%2 := by omega
      simp [id,pending]

theorem refused {x : Byte} {xs} (bound : List.length (x::xs) ≤ 4096) {b}
    (low : b ≤ x.val) (past) :
    paidRun (x::xs) ⟨b,past⟩ =
      ⟨some (1024,x),.short (b%2) (x.val-b) ⟨0,(pending 0 x.val b).reverse ++ past⟩⟩ := by
  rw [(all_stages bound _).2.2,predict]
  simp only [readFirst,issue,promise,short_chain 0 x.val b (by decide) low,Nat.zero_add]
end RecursiveCalls
