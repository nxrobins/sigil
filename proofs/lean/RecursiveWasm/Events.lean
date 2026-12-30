import RecursiveWasm.Refusal

namespace RecursiveWasm
open CodecWasm
open RecursiveCalls hiding word
open DirectCalls

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

open Codec (Byte Bytes)

def callLog (e : Tick) : Option Token :=
  match e.2 with
  | .enter i x => some (.enter (i-8) x)
  | .leave i v => some (.leave (i-8) v)
  | _ => none

def readLog (e : Tick) : Option (Nat × Byte) :=
  match e.2 with
  | .read p x => some (p,x)
  | _ => none

def payments (e : Tick) : Option Unit :=
  match e.2 with
  | .paid => some ()
  | _ => none

theorem passes {α} (k : Tick → Option α) (silent : ∀ d, k (d,.quiet) = none) (d n) :
    (quiet d n).filterMap k = [] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [quiet,List.replicate_succ,List.filterMap_cons,silent]; exact ih

theorem drop_quiet (d n) : (quiet d n).filterMap callLog = [] :=
  passes _ (fun _ => rfl) d n

theorem announced (i d x) (hi : i < 2) :
    (won i d x).filterMap callLog = chain i x ++ [.leave i (flag i x)] := by
  induction x generalizing i d with
  | zero => simp [won,leafTicks,drop_quiet,chain,callLog]
  | succ x ih =>
    simp only [won,descent,ascent,List.filterMap_append,drop_quiet,
      ih (1-i) (d+1) (by omega)]
    simp [callLog,chain]

theorem complete_calls (x : Byte) (xs) :
    (goodTape x).filterMap callLog = (promise (x::xs)).events := by
  simp only [goodTape,List.filterMap_append,announced 0 2 x.val (by decide),
    paidTape,beforePay,loadedTicks,List.filterMap_append,drop_quiet,lastTicks]
  simp [callLog,promise]

theorem partial_calls (i d x b) :
    (lost i d x b).filterMap callLog = pending (1-i) (x-1) b := by
  induction b generalizing i d x with
  | zero => simp [lost,failed,drop_quiet,pending,callLog]
  | succ b ih =>
    simp only [lost,descent,List.filterMap_append,drop_quiet,ih]
    simp [pending,callLog]

theorem failed_calls (x : Byte) (b) :
    (badTape x b).filterMap callLog = pending 0 x.val b := by
  cases b with
  | zero => rfl
  | succ b =>
    simp only [badTape,paidTape,beforePay,loadedTicks,List.filterMap_append,drop_quiet,
      partial_calls]
    simp [callLog,pending]

theorem reads_won (i d x) : (won i d x).filterMap readLog = [] := by
  induction x generalizing i d with
  | zero => rfl
  | succ x ih =>
    rw [won,List.filterMap_append,List.filterMap_append,ih]
    rfl

theorem reads_lost (i d x b) : (lost i d x b).filterMap readLog = [] := by
  induction b generalizing i d x with
  | zero => rfl
  | succ b ih => rw [lost,List.filterMap_append,ih]; rfl

theorem ownership (xs b) : (schedule xs b).filterMap readLog = (readFirst xs).toList := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    rw [schedule]
    split
    · cases b with
      | zero => rfl
      | succ b => rw [badTape,List.filterMap_append,reads_lost]; rfl
    rw [goodTape,List.filterMap_append,List.filterMap_append,reads_won]
    rfl

end RecursiveWasm
