import DirectCalls.Trace

namespace DirectCalls
open Codec.Air

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

-- A query suspends a complete caller. Only the returned word enters
-- its continuation. The helper receives neither the registers nor a heap.
inductive Plan where
  | bad
  | ret (v : Nat)
  | ask (id arg : Nat) (resume : Nat → Plan)

abbrev Oracle := Nat → Nat → Option Answer
abbrev Runner := Nat → Nat → Ledger → Finish

def record (i x : Nat) (a b : Answer) : Answer :=
  ⟨b.value,.enter i x :: (a.events ++ .leave i a.value :: b.events)⟩

def inferRow (book : Oracle) : Plan → Option Answer
  | .bad => none
  | .ret y => some ⟨y,[]⟩
  | .ask i x next => do
    let row ← book i x
    let more ← inferRow book (next row.value)
    return record i x row more

-- Execute online. A short debit never consults the callee. A failed
-- child cannot write the destination, post a return or resume the caller.
def performPlan (runChild : Runner) : Plan → Ledger → Finish
  | .bad,_ => .fault
  | .ret y,s => .ok y s
  | .ask i x next,s => debit i x s fun a =>
      (runChild i x a).resume fun y b => performPlan runChild (next y) (post b i y)

def Realizes (book : Oracle) (runChild : Runner) :=
  ∀ i x a, book i x = some a → ∀ s, runChild i x s = issue a s

theorem compose {book runChild} (h : Realizes book runChild) (p : Plan)
    (a : Answer) (ok : inferRow book p = some a) (s : Ledger) :
    performPlan runChild p s = issue a s := by
  induction p generalizing a s with
  | bad => contradiction
  | ret y =>
    cases ok
    rfl
  | ask i x next ih =>
    simp only [inferRow,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨row,child,more,tail,rfl⟩ := ok
    rcases s with ⟨_|n,log⟩
    · rfl
    simp only [performPlan,debit,h i x row child,issue,record,play,play_append]
    rw [play_resume]
    simp only [Finish.resume,ih row.value more tail,issue]

theorem declared {book i x next a} (h : inferRow book (.ask i x next) = some a) :
    ∃ row more, book i x = some row ∧ inferRow book (next row.value) = some more ∧
      a = record i x row more := by
  simp only [inferRow,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨row,left,more,right,rfl⟩ := h
  exact ⟨_,_,left,right,rfl⟩

-- Derivations record the checked precondition at every reachable query,
-- including nested requests in the continuation after earlier calls.
inductive Checked (book : Oracle) : Plan → Answer → Prop where
  | ret (y) : Checked book (.ret y) ⟨y,[]⟩
  | ask {i x next row more} : book i x = some row → Checked book (next row.value) more →
      Checked book (.ask i x next) (record i x row more)

theorem derivation {book p a} (ok : inferRow book p = some a) : Checked book p a := by
  induction p generalizing a with
  | bad => contradiction
  | ret y => cases ok; exact .ret y
  | ask i x next ih =>
    obtain ⟨row,more,left,right,rfl⟩ := declared ok
    exact .ask left (ih _ right)

theorem infer_complete {book p a} (h : Checked book p a) : inferRow book p = some a := by
  induction h with
  | ret => rfl
  | ask left _ ih => simp [inferRow,left,ih]

end DirectCalls
