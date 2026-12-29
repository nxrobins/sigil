import RecursiveCalls.Entry

namespace RecursiveCalls
open Codec.Air
open DirectCalls

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

open Codec (Bytes Byte)

structure Observation where
  read : Option (Nat × Byte)
  outcome : Finish
deriving DecidableEq, Repr

def observe (run : Runner) (xs : Bytes) (s : Ledger) : Request → Observation
  | .finish p => ⟨none,performPlan run p s⟩
  | .read ptr k =>
    if ptr < 1024 then ⟨none,.fault⟩ else
    match xs[ptr-1024]? with
    | none => ⟨none,.fault⟩
    | some x => ⟨some (ptr,x),performPlan run (k x.val) s⟩

def readFirst : Bytes → Option (Nat × Byte)
  | [] => none
  | x::_ => some (1024,x)

def payload : Bytes → Bytes
  | [] => []
  | x::_ => if x.val % 2 = 0 then [x] else []

def cost : Bytes → Nat
  | [] => 0
  | x::_ => x.val+1

def promise : Bytes → Answer
  | [] => ⟨offset,[]⟩
  | x::_ => ⟨offset+flag 0 x.val,
      .enter 0 x.val :: (chain 0 x.val ++ [.leave 0 (flag 0 x.val)])⟩

theorem invoice (xs) : due (promise xs).events = cost xs := by
  cases xs with
  | nil => rfl
  | cons x xs => simp [promise,due,add_due,cost,(chain_size 0 x.val).2]

theorem stacked (xs) : Nested parity (promise xs).events := by
  cases xs with
  | nil => exact .nil
  | cons x xs =>
    have row := parity_lookup (i := 0) (by decide) x.isLt
    exact .push row (well_nested certified row) .nil

theorem tight (xs) : cost xs ≤ 256 ∧ cost [255] = 256 := by
  refine ⟨?_,rfl⟩
  cases xs with
  | nil => decide
  | cons x xs => exact x.isLt

theorem word {x : Byte} : offset + flag 0 x.val < 2^63 := by
  unfold flag offset
  split <;> decide

def predict (xs : Bytes) (s : Ledger) : Observation :=
  ⟨readFirst xs,issue (promise xs) s⟩

def Supplies (run : Runner) : Prop :=
  ∀ x : Byte, ∀ s, run 0 x.val s = issue (answer 0 x.val) s

theorem call_entry {run} (ok : Supplies run) (xs : Bytes) (s) :
    observe run xs s (request xs.length) = predict xs s := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    have valid : inferRow (lookup parity) (.ask 0 x.val packResult) =
        some (promise (x::xs)) := by
      simp only [inferRow,parity_lookup (i:=0) (by decide) x.isLt,
        Option.bind_eq_bind,Option.bind_some,answer,packResult,if_pos word]
      rfl
    have full := compose (realizes certified) _ _ valid s
    change Observation.mk (some (1024,x)) (performPlan run (.ask 0 x.val packResult) s) = _
    unfold predict
    rw [←full]
    rcases s with ⟨_|n,past⟩
    · rfl
    simp only [performPlan,debit,ok x,
      realizes certified 0 _ _ (parity_lookup (i:=0) (by decide) x.isLt),readFirst]
    unfold issue
    rw [play_resume,play_resume]
    simp only [Finish.resume,answer,packResult,if_pos word,performPlan]

def sourceRun (xs : Bytes) (s) := observe (typedRun 256) xs s (fromSyntax xs.length)
def airRun (xs : Bytes) (s) := observe (executeGroup parity 256) xs s (mainBody mainFn xs.length)
def paidRun (xs : Bytes) (s) :=
  observe (runPaid [(code 0).meter,(code 1).meter] parity 256) xs s
    (fromPaid mainFn.meter xs.length)

theorem all_stages {xs} (bound : List.length xs ≤ 4096) (s) :
    sourceRun xs s = predict xs s ∧ airRun xs s = predict xs s ∧ paidRun xs s = predict xs s := by
  rw [sourceRun,airRun,paidRun,typed_main bound,air_main bound,paid_main bound,typed_simulates]
  have direct := call_entry (run := executeGroup parity 256)
    (fun x t => (helpers (i:=0) (by decide) x.isLt t).1) xs s
  exact ⟨direct,direct,call_entry (fun x t => (helpers (i:=0) (by decide) x.isLt t).2) xs s⟩
end RecursiveCalls
