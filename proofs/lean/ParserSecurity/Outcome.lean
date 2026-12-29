import ParserSecurity.Agreement

namespace ParserSecurity
open Fallible ResultWasm

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def adequate (xs : Input) (b m : Nat) :=
  (classify xs).credits ≤ b ∧ ResultLowering.need xs ≤ m

theorem finishes {o xs b m q ts t p} (run : Run o xs b m q ts t p)
    (lim : xs.length ≤ 4096) : p = none ↔ adequate xs b m := by
  rw [(run.exact lim).2.1,completion,ResultLowering.space]
  rfl

theorem returns {o xs b m q ts t} (run : Run o xs b m q ts t none)
    (lim : xs.length ≤ 4096) :
    t = .returned (packed xs (predict .aligned xs)) (finalMem .aligned xs) ∧
    publish xs t none = some (requested xs) := by
  obtain ⟨_,lp,l⟩ := run.exact lim
  have done := l.returned lp.symm
  refine ⟨done,?_⟩
  rw [done]
  simp only [publish,read_result _ _ lim,corrected_output]

def Output (xs : Input) (ts : List Tick) (s : State) :=
  ∃ w a, s = .returned w a ∧ w < 2^63 ∧
    ((w%4294967296 = 0 ∧ w/4294967296 = 1024) ∨
      (w%4294967296 = 1 ∧ base xs ≤ w/4294967296 ∧ w/4294967296 + 1 = cursor xs a)) ∧
    ∀ ram, slice (ts.foldl Tick.update (page ram xs (fresh xs)))
      (w/4294967296) (w%4294967296) = requested xs

theorem output {o xs b m q ts t} (run : Run o xs b m q ts t none)
    (lim : xs.length ≤ 4096) : Output xs ts t := by
  obtain ⟨done,h⟩ := returns run lim
  rw [done] at h
  simp only [publish] at h
  refine ⟨_,_,done,feasible_word _ _ lim,(abi h (fun _ => 0)).1,fun ram => ?_⟩
  rw [(enforce lim run.pre).applied,done]
  exact (abi h ram).2

def Outcome (o : Order) (xs : Input) (b m : Nat) (q : Tape) (ts : List Tick)
    (s : State) (p : Option Signal) :=
  (p = none ↔ adequate xs b m) ∧
  (p = none → Output xs ts s ∧ publish xs s none = some (requested xs)) ∧
  (∀ e, p = some e →
    next o xs (b-spent q) (m-held q) s = some (denial s e) ∧
    Insufficient s e (b-spent q) (m-held q) ∧ publish xs s p = none)

theorem outcome {o xs b m q ts s p} (run : Run o xs b m q ts s p)
    (lim : xs.length ≤ 4096) : Outcome o xs b m q ts s p := by
  refine ⟨finishes run lim,?_,?_⟩
  · rintro rfl
    exact ⟨output run lim,(returns run lim).2⟩
  · rintro e rfl
    obtain ⟨eq,_,no,_,empty⟩ := run.refused lim
    exact ⟨eq,no,empty⟩

theorem total (o : Order) (xs : Input) (lim : xs.length ≤ 4096) (b m : Nat) :
    ∃ q ts s p, Run o xs b m q ts s p := by
  obtain ⟨_,h⟩ := simulation o .aligned xs lim b m
  obtain ⟨_,walk⟩ := exists_walk h.run.path
  exact ⟨_,_,_,_,walk,h.run⟩

theorem funded (o : Order) (xs : Input) (lim : xs.length ≤ 4096) {b m : Nat}
    (cash : 7 ≤ b) (space : 37 ≤ m) :
    ∃ q ts s, Run o xs b m q ts s none ∧ Output xs ts s := by
  obtain ⟨q,ts,s,p,run⟩ := total o xs lim b m
  obtain ⟨fees,width,_⟩ := ResultLowering.limit xs
  have done := (finishes run lim).mpr ⟨Nat.le_trans fees cash,Nat.le_trans width space⟩
  subst p
  exact ⟨q,ts,s,run,output run lim⟩

-- Every concrete prefix embeds in a unique metered execution. When its
-- next instruction is denied, neither a debit nor an allocation commits.
theorem continues {o xs b m q ts s} (lim : xs.length ≤ 4096)
    (pre : Prefix o xs b m q ts s) :
    ∃ tail t p, Metered o .aligned xs (b-spent q) (m-held q) s tail t p ∧
      (∀ r u z, Metered o .aligned xs (b-spent q) (m-held q) s r u z →
        r = tail ∧ u = t ∧ z = p) ∧ paid .aligned xs b m = q ++ tail ∧ p = pending .aligned xs b m := by
  obtain ⟨_,sim⟩ := simulation o .aligned xs lim b m
  obtain ⟨tail,eq,run⟩ := prefix_path sim.run pre.walk.path pre.cash pre.room
  exact ⟨_,_,_,run,fun _ _ _ h => run.unique h,eq,rfl⟩

end ParserSecurity
