import HttpHost.Route

namespace HttpHost

/-- Previous value of the atomic increment, spawn result and number of
    timely receives before the first timeout or disconnect. A silent
    (pending or abandoned) worker cannot send Done. -/
structure Schedule where
  previous : Nat := 0
  spawn : Bool := true
  timely : Nat := 7
  deriving Repr, DecidableEq

inductive Slot where
  | full | failed | held
  deriving Repr, DecidableEq

def reserve (s : Schedule) : Slot :=
  if s.previous ≥ 64 then .full else if s.spawn then .held else .failed

/-- Local balance after fetch_add followed by a compensating fetch_sub
    or the worker's guard drop. No claim about a concurrent counter read. -/
def delta (slot : Slot) (exited : Bool) : Nat :=
  (1 : Nat) - (if slot ≠ .held ∨ exited then 1 else 0)

theorem slot_held {s} : reserve s = .held ↔ s.previous < 64 ∧ s.spawn = true := by
  unfold reserve
  split <;> simp_all <;> omega

theorem balance (s) :
    delta (reserve s) true = 0 ∧
    (delta (reserve s) false = 1 ↔ s.previous < 64 ∧ s.spawn = true) := by
  simp [delta,← slot_held]
  split <;> simp_all

/-- At most seven calls to recv_timeout. Sender attempts one Hop per
    validated redirect and one before the response read, then Done. -/
def receive : Nat → Nat → Nat → Option Answer → Option Answer
  | 0,_,_,_ => none
  | _+1,0,_,_ => none
  | _+1,_+1,0,a => a
  | n+1,t+1,h+1,a => receive n t h a

theorem windows (n t h a) : receive n t h a =
    if h < n ∧ h < t then a else none := by
  induction n generalizing t h with
  | zero => simp [receive]
  | succ n ih =>
    cases t <;> cases h <;> simp [receive,ih]

def watch (t : Nat) (w : Work) : Answer :=
  (receive 7 t w.beats w.done).getD (.deny (-502))

theorem observed {p g v i q t} :
    let w := run p g v 6 i q
    watch t w = if w.beats < t then w.done.getD (.deny (-502)) else .deny (-502) := by
  obtain ⟨h,n⟩ := budget p g v 6 i q
  have b : (run p g v 6 i q).beats < 7 := by omega
  simp only [watch,windows,b,true_and]
  split <;> rfl

theorem timeout {t w} (slow : t ≤ w.beats) : watch t w = .deny (-502) := by
  simp [watch,windows,Nat.not_lt.mpr slow]

theorem missing_done {w} (h : w.done = none) (t) : watch t w = .deny (-502) := by
  simp [watch,windows,h]

theorem timely {p g v i q t a} (h : (run p g v 6 i q).done = some a)
    (fast : (run p g v 6 i q).beats < t) : watch t (run p g v 6 i q) = a := by
  rw [observed]
  simp [fast,h]

end HttpHost
