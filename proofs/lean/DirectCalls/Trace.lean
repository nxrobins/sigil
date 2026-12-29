import Codec.Evidence

namespace DirectCalls
open Codec.Air

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

-- A row lists the calls made *inside* the function in chronological
-- order. Entering the function is charged by its caller, exactly once.
inductive Token where
  | enter (id arg : Nat)
  | leave (id result : Nat)
deriving DecidableEq, Repr

structure Answer where
  value : Nat
  events : List Token
deriving DecidableEq, Repr

structure Contract where
  revision : Nat
  rows : List Answer
deriving DecidableEq, Repr

def Contract.lookup (c : Contract) (x : Nat) := c.rows[x]?

structure Ledger where
  left : Nat
  past : List Token
deriving DecidableEq, Repr

inductive Finish where
  | ok (y : Nat) (s : Ledger)
  | short (id arg : Nat) (s : Ledger)
  | fault
deriving DecidableEq, Repr

def Finish.resume (a : Finish) (next : Nat → Ledger → Finish) :=
  match a with
  | .ok y s => next y s
  | failed => failed

def post (s : Ledger) (i y : Nat) := {s with past := .leave i y :: s.past}

def debit (i x : Nat) (s : Ledger) (next : Ledger → Finish) :=
  match s.left with
  | 0 => Finish.short i x s
  | n+1 => next ⟨n,.enter i x :: s.past⟩

def play : List Token → Ledger → (Ledger → Finish) → Finish
  | [],s,k => k s
  | .enter i x :: rest,s,k => debit i x s fun a => play rest a k
  | .leave i y :: rest,s,k => play rest (post s i y) k

def issue (a : Answer) (s : Ledger) := play a.events s (.ok a.value)

def due : List Token → Nat
  | [] => 0
  | .enter .. :: rest => due rest + 1
  | .leave .. :: rest => due rest

theorem play_append (xs ys : List Token) (s k) :
    play (xs ++ ys) s k = play xs s (fun a => play ys a k) := by
  induction xs generalizing s with
  | nil => rfl
  | cons e xs ih =>
    cases e with
    | enter i x =>
      rcases s with ⟨_|n,log⟩
      · rfl
      exact ih _
    | leave i y => exact ih _

theorem play_resume (xs : List Token) (s k next) :
    (play xs s k).resume next = play xs s (fun a => (k a).resume next) := by
  induction xs generalizing s with
  | nil => rfl
  | cons e xs ih =>
    cases e with
    | enter i x =>
      rcases s with ⟨_|n,log⟩
      · rfl
      exact ih _
    | leave i y => exact ih _

def advance (s : Ledger) (xs : List Token) : Ledger :=
  ⟨s.left - due xs, xs.reverse ++ s.past⟩

theorem funded (xs : List Token) (s k) (enough : due xs ≤ s.left) :
    play xs s k = k (advance s xs) := by
  induction xs generalizing s with
  | nil => simp [play,advance,due]
  | cons e xs ih =>
    rcases s with ⟨n,log⟩
    cases e with
    | leave i y =>
      rw [play,ih (post ⟨n,log⟩ i y) enough]
      simp [advance,post,due]
    | enter i x =>
      cases n with
      | zero => simp [due] at enough
      | succ n =>
        change play xs ⟨n,_⟩ k = _
        rw [ih ⟨n,.enter i x :: log⟩ (Nat.le_of_succ_le_succ enough)]
        simp [advance,due]

def Refusal (xs : List Token) (s : Ledger) (out : Finish) : Prop :=
  ∃ pre i x rest, xs = pre ++ .enter i x :: rest ∧ due pre = s.left ∧
    out = .short i x (advance s pre)

theorem underfunded (xs : List Token) (s : Ledger) (k) (low : s.left < due xs) :
    Refusal xs s (play xs s k) := by
  induction xs generalizing s with
  | nil => exact False.elim (Nat.not_lt_zero _ low)
  | cons e xs ih =>
    rcases s with ⟨n,log⟩
    cases e with
    | leave i y =>
      obtain ⟨pre,j,x,rest,rfl,h,a⟩ := ih (post ⟨n,log⟩ i y) low
      refine ⟨.leave i y::pre,j,x,rest,rfl,h,?_⟩
      rw [play,a]
      simp [advance,due,post]
    | enter i x =>
      cases n with
      | zero => exact ⟨[],i,x,xs,rfl,rfl,rfl⟩
      | succ n =>
        obtain ⟨pre,j,z,rest,rfl,h,a⟩ :=
          ih ⟨n,.enter i x :: log⟩ (Nat.lt_of_succ_lt_succ low)
        refine ⟨.enter i x :: pre,j,z,rest,rfl,congrArg Nat.succ h,?_⟩
        rw [play]
        simp only [debit,a]
        simp [advance,due]

theorem issue_iff (a : Answer) (s : Ledger) (y w) :
    issue a s = .ok y w ↔ due a.events ≤ s.left ∧ y = a.value ∧ w = advance s a.events := by
  unfold issue
  by_cases h : due a.events ≤ s.left
  · rw [funded _ _ _ h]
    simp [h,eq_comm]
  obtain ⟨_,_,_,_,_,_,q⟩ := underfunded a.events s (.ok a.value) (by omega)
  simp [q,h]

end DirectCalls
