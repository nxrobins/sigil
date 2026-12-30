import ParserSecurity.History

namespace ParserSecurity
open Fallible ResultWasm

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem work_bound (xs : Input) : (schedule .aligned xs).length ≤ 202 := by
  match xs with
  | [] | [_] => change 16 ≤ 202; decide
  | a::b::_ =>
    have digit (x : Nat) : (digitTicks x).length ≤ 37 := by
      unfold digitTicks
      split
      · simp [quiet,buildTicks]
      split <;> simp [quiet,buildTicks]
    have pair : (pairTicks a.val b.val).length ≤ 132 := by
      have first := digit a.val
      have second := digit b.val
      unfold pairTicks
      split
      · split
        all_goals simp [passTicks,stopTicks,combineTicks,inspectTag,beforeDigit,quiet,buildTicks] <;> omega
      · simp [stopTicks,beforeDigit,inspectTag,quiet]; omega
    have dispatch (send t x) : (dispatchTicks send t x).length ≤ 41 := by
      cases send <;> simp [dispatchTicks,ignoreTicks,emitTicks,quiet]
    rw [schedule]
    simp only [List.length_append]
    have n (x y) : (entryTicks x y).length = 29 := rfl
    rw [n]
    exact Nat.add_le_add (Nat.add_le_add_left pair _) (dispatch _ _ _)

def chooseTick (s : State) (b m : Nat) (p : Proposal) :=
  if afford b m p.signal then commit s p.signal p.dest else denial s p.signal

def next (o : Order) (xs : Input) (b m : Nat) (s : State) :=
  (propose o .aligned xs s).map (chooseTick s b m)

theorem next_step {o xs s e t} (step : Step o .aligned xs s e t) (b m : Nat) :
    next o xs b m s =
      some (if afford b m e then commit s e t else denial s e) := by
  cases step with
  | intro h _ => rw [next,h]; rfl

def spent (q : Tape) := charged (observed q)
def held (q : Tape) := reserved (observed q)

-- Prefixes are defined by executed instructions and affordable totals.
-- No assumption of a completed execution or a particular schedule.
structure Prefix (o : Order) (xs : Input) (b m : Nat) (q : Tape) (ts : List Tick)
    (s : State) : Prop where
  walk : Walk o xs (start o .aligned xs) q ts s
  cash : spent q ≤ b
  room : held q ≤ m

theorem reaches {o xs b m q t p} (run : Metered o .aligned xs b m (start o .aligned xs) q t p)
    (n : Nat) : ∃ s ts, Prefix o xs b m (q.take n) ts s ∧
      Metered o .aligned xs (b-spent (q.take n)) (m-held (q.take n)) s (q.drop n) t p := by
  obtain ⟨s,path,credit,room,finish⟩ := run.cut n
  obtain ⟨ts,w⟩ := exists_walk path
  exact ⟨s,ts,⟨w,credit,room⟩,finish⟩

theorem counted (e q) :
    spent (e::q) = credits e + spent q ∧ held (e::q) = reservation e + held q := by
  cases e <;> simp [spent,held,observed,charged,reserved,credits,reservation]

theorem step_sum (q e) :
    spent (q ++ [e]) = spent q + credits e ∧ held (q ++ [e]) = held q + reservation e := by
  induction q with
  | nil => cases e <;> simp [spent,held,observed,charged,reserved,credits,reservation]
  | cons a q ih =>
    rw [List.cons_append,(counted ..).1,(counted ..).2,ih.1,ih.2,
      (counted a q).1,(counted a q).2,Nat.add_assoc,Nat.add_assoc]
    exact ⟨rfl,rfl⟩

theorem Walk.advance {o xs s q ts t e u} (w : Walk o xs s q ts t)
    (step : Step o .aligned xs t e u) : Walk o xs s (q ++ [e]) (ts ++ [commit t e u]) u := by
  induction w with
  | nil => exact .cons step .nil
  | cons h _ ih => exact .cons h (ih step)

theorem extend_iff {o xs b m q ts s e t} (pre : Prefix o xs b m q ts s)
    (step : Step o .aligned xs s e t) :
    Prefix o xs b m (q ++ [e]) (ts ++ [commit s e t]) t ↔ afford (b-spent q) (m-held q) e := by
  obtain ⟨walk,cash,room⟩ := pre
  obtain ⟨fee,amount⟩ := step_sum q e
  unfold afford
  constructor
  · rintro ⟨_,more,more'⟩
    omega
  · intro ok
    exact ⟨walk.advance step,by omega,by omega⟩

def Insufficient (s : State) (e : Signal) (b m : Nat) : Prop :=
  (request s = .call 0 [1] ∧ e = .pay ∧ b = 0) ∨
  ∃ n, request s = .call 4 [n] ∧ e = .alloc n ∧ (n = 1 ∨ n = 12) ∧ m < n

def Frontier (o : Order) (xs : Input) (s : State) (b m : Nat) : Prop :=
  (next o xs b m s = none ∧ s = .returned (packed xs (predict .aligned xs)) (finalMem .aligned xs)) ∨
  ∃ e t tick, Step o .aligned xs s e t ∧ next o xs b m s = some tick ∧
    Protected o xs tick ∧
    ((afford b m e ∧ tick = commit s e t) ∨
      (¬afford b m e ∧ tick = denial s e ∧ Insufficient s e b m))

theorem frontier {o xs s b m q t p} (run : Metered o .aligned xs b m s q t p)
    (valid : Valid xs s.arena)
    (done : p = none → t = .returned (packed xs (predict .aligned xs)) (finalMem .aligned xs)) :
    Frontier o xs s b m := by
  cases run with
  | done => exact .inl ⟨rfl,done rfl⟩
  | paid step ok _ =>
    exact .inr ⟨_,_,_,step,by rw [next_step step,if_pos ok],
      protected_step step valid,.inl ⟨ok,rfl⟩⟩
  | refuse step no =>
    obtain ⟨safe,why⟩ := protected_denial step valid no
    exact .inr ⟨_,_,_,step,by rw [next_step step,if_neg no],safe,.inr ⟨no,rfl,why⟩⟩

structure Enforced (o : Order) (xs : Input) (b m : Nat) (q : Tape) (ts : List Tick)
    (s : State) : Prop where
  length : ts.length = q.length
  bounded : ts.length ≤ 202
  funds : (b - spent q) + spent q = b ∧ (m - held q) + held q = m
  heapSize : s.arena.bump = base xs + held q
  contents : s.arena.data = written (observed q)
  valid : Valid xs s.arena
  every : ∀ tick ∈ ts, Protected o xs tick
  applied : ∀ ram, ts.foldl Tick.update (page ram xs (fresh xs)) = page ram xs s.arena
  edge : Frontier o xs s (b-spent q) (m-held q)

theorem enforce {o xs b m q ts s} (lim : xs.length ≤ 4096) (pre : Prefix o xs b m q ts s) :
    Enforced o xs b m q ts s := by
  obtain ⟨walk,cash,space⟩ := pre
  obtain ⟨valid,each,applied⟩ := walk.safe (initial lim)
  obtain ⟨t,sim⟩ := simulation o .aligned xs lim b m
  obtain ⟨tail,_,finish⟩ := prefix_path sim.run walk.path cash space
  obtain ⟨_,full⟩ := exists_walk (execution o .aligned xs lim)
  exact ⟨walk.length,by rw [walk.length]; exact Nat.le_trans (full_length walk full) (work_bound xs),
    ⟨Nat.sub_add_cancel cash,Nat.sub_add_cancel space⟩,walk.path.updates.2,
    walk.path.updates.1,valid,each,applied,frontier finish valid sim.returned⟩

end ParserSecurity
