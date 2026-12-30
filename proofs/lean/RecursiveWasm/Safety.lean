import RecursiveWasm.Bounds

namespace RecursiveWasm
open CodecWasm
open RecursiveCalls hiding word
open DirectCalls

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

open Codec (Byte Bytes)

def balance : State → Nat
  | .live _ _ b | .done _ b => b
  | _ => 0

def costEvent (e : Event) : Nat := if e = .paid then 1 else 0
def spent (t : Tape) := (t.filterMap payments).length

theorem cost_cons (e : Tick) (t) : spent (e::t) = costEvent e.2 + spent t := by
  rcases e with ⟨d,v⟩
  cases v <;> simp [spent,costEvent,payments,Nat.add_comm]

def Accounts (b : Nat) (q : Event × State) :=
  q.2 = .trap ∨ costEvent q.1 + balance q.2 = b

theorem per_op (m p f r b) : Accounts b (instruction m p f r b) := by
  have done (v : Word) : Accounts b (pop r v b) := by
    cases r <;> simp [Accounts,pop,balance,costEvent]
  unfold instruction
  dsimp only
  split
  all_goals repeat' first
    | exact done _
    | exact Or.inl rfl
    | (apply Or.inr; simp [push,costEvent,balance,Nat.add_comm]; done)
    | split

theorem pays (m p n s) (ok : (steps m p n s).1 ≠ .trap) :
    balance (steps m p n s).1 + spent (steps m p n s).2 = balance s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    cases s with
    | done | exhausted | trap => rfl
    | live f r b =>
      have localLaw := per_op m p f r b
      cases act : instruction m p f r b with
      | mk e t =>
        rw [act] at localLaw
        simp only [steps,tick,act,cost_cons] at ok ⊢
        change balance (steps m p n t).1 + (costEvent e + spent (steps m p n t).2) = b
        rcases localLaw with trap|charged
        · change t = .trap at trap
          subst t
          cases n <;> exact (ok rfl).elim
        change costEvent e + balance t = b at charged
        have := ih t ok
        omega

theorem no_trap {xs} (bound : List.length xs ≤ 4096) (b n) :
    (evaluate fromAIR xs b n).1 ≠ .trap := by
  by_cases ge : time xs b ≤ n
  · rw [exact_end bound ge]
    cases xs with
    | nil => exact nofun
    | cons x xs => simp only [outcome]; split <;> exact nofun
  have live := (cut xs b n bound).2.1.mpr (Nat.lt_of_not_ge ge)
  change Running (evaluate fromAIR xs b n).1 at live
  intro trap
  rw [trap] at live
  exact live

theorem conservation {xs} (bound : List.length xs ≤ 4096) (b n) :
    balance (evaluate fromAIR xs b n).1 + spent (evaluate fromAIR xs b n).2 = b :=
  pays fromAIR (install xs) n (start fromAIR xs.length b) (no_trap bound b n)

theorem safe_prefix {xs} (bound : List.length xs ≤ 4096) (b n) :
    let z := evaluate fromAIR xs b n
    z.1 ≠ .trap ∧ Within 257 z.2 ∧ balance z.1 + spent z.2 = b ∧
      (z.2.filterMap readLog).IsPrefix (readFirst xs).toList := by
  refine ⟨no_trap bound b n,?_,conservation bound b n,?_⟩
  · intro e h
    unfold evaluate at h
    rw [(cut xs b n bound).1] at h
    exact depth_bound xs b _ (List.mem_of_mem_take h)
  · unfold evaluate
    rw [(cut xs b n bound).1,←ownership xs b]
    exact (List.take_prefix n (schedule xs b)).filterMap _

theorem payment_total {xs b n} (bound : List.length xs ≤ 4096) (enough : time xs b ≤ n) :
    spent (evaluate fromAIR xs b n).2 = min b (cost xs) := by
  have eq := conservation bound b n
  rw [exact_end bound enough] at eq ⊢
  cases xs with
  | nil => rw [cost,Nat.min_zero]; rfl
  | cons x xs =>
    simp only [outcome,cost] at eq ⊢
    split at eq <;> simp only [balance] at eq <;> omega

end RecursiveWasm
