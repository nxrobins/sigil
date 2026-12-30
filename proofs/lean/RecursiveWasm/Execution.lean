import RecursiveWasm.Entry

namespace RecursiveWasm
open CodecWasm
open RecursiveCalls hiding word
open DirectCalls

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

open Codec (Byte Bytes)

def lastTicks (v : Nat) := quiet 1 6 ++ [(1,Event.returned (offset+v))]

theorem last_return (p n x b) :
    Follows fromAIR p (leaveTo (rootFrame n x) [] (flag 0 x) b)
      (lastTicks (flag 0 x)) (.done (word (offset+flag 0 x)) b) := by
  unfold flag
  split <;> rfl

def goodTape (x : Byte) :=
  paidTape x ++ won 0 2 x.val ++ lastTicks (flag 0 x.val)

def badTape (x : Byte) : Nat → Tape
  | 0 => zeroTape x
  | b+1 => paidTape x ++ lost 0 2 x.val b

def leftOpen (n x : Nat) : Nat → Callers
  | 0 => []
  | b+1 => outstanding 0 x [rootFrame n x] b

def stopFrame (n x : Nat) : Nat → Frame
  | 0 => initialDebit n x
  | b+1 => blockedAt 0 x b

def schedule : Bytes → Nat → Tape
  | [],_ => emptyTape
  | x::_,b => if b ≤ x.val then badTape x b else goodTape x

def outcome : Bytes → Nat → State
  | [],b => .done (word offset) b
  | x::xs,b =>
    if b ≤ x.val then .exhausted (leftOpen (xs.length+1) x.val b) (stopFrame (xs.length+1) x.val b)
    else .done (word (offset + flag 0 x.val)) (b-(x.val+1))

theorem returned (p : Page) (n b) (bound : n+1 ≤ 4096) (x : Byte) (h : p 1024 = x)
    (enough : x.val < b) :
    Follows fromAIR p (start fromAIR (n+1) b) (goodTape x)
      (.done (word (offset + flag 0 x.val)) (b-(x.val+1))) := by
  let c := b-(x.val+1)
  have push := first_call p n (c+x.val) bound
  rw [h,show c+x.val+1 = b by unfold c; omega] at push
  exact (push.join (wins p 0 x.val (by decide) x.isLt (rootFrame (n+1) x.val) rfl [] c)).join
    (last_return p (n+1) x.val c)

theorem short (p : Page) (n b) (bound : n+1 ≤ 4096) (x : Byte) (h : p 1024 = x)
    (low : b ≤ x.val) :
    Follows fromAIR p (start fromAIR (n+1) b) (badTape x b)
      (.exhausted (leftOpen (n+1) x.val b) (stopFrame (n+1) x.val b)) := by
  cases b with
  | zero => rw [←h]; exact no_credit p n bound
  | succ b =>
    have push := first_call p n b bound
    rw [h] at push
    exact push.join (loses p 0 x.val b (by decide) x.isLt low (rootFrame (n+1) x.val) [])

theorem execution (xs : Bytes) (b) (bound : xs.length ≤ 4096) :
    Follows fromAIR (install xs) (start fromAIR xs.length b) (schedule xs b) (outcome xs b) := by
  cases xs with
  | nil => exact empty_run _ _
  | cons x xs =>
    simp only [schedule,outcome,List.length_cons]
    split
    · exact short _ _ _ bound _ rfl ‹_›
    exact returned _ _ _ bound _ rfl (by omega)

theorem terminal (xs b) : ¬Running (outcome xs b) := by
  cases xs with
  | nil => exact id
  | cons x xs => rw [outcome]; split <;> exact id

def time : Bytes → Nat → Nat
  | [],_ => 16
  | x::_,b => if b ≤ x.val then 21+18*b else 42+21*x.val

theorem exact_time (xs b) : (schedule xs b).length = time xs b := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    simp only [schedule,time]
    split
    · cases b with
      | zero => rfl
      | succ b =>
        simp only [badTape,List.length_append,lost_length,
          show (paidTape x).length = 23 from rfl]
        omega
    simp only [goodTape,List.length_append,won_length,show (paidTape x).length = 23 from rfl,
      show (lastTicks (flag 0 x.val)).length = 7 from rfl]
    omega

theorem cut (xs : Bytes) (b n) (bound : xs.length ≤ 4096) :
    let result := steps fromAIR (install xs) n (start fromAIR xs.length b)
    result.2 = (schedule xs b).take n ∧ (Running result.1 ↔ n < time xs b) ∧
      (time xs b ≤ n → result.1 = outcome xs b) := by
  simpa only [exact_time] using (execution xs b bound).cuts (terminal xs b) n

end RecursiveWasm
