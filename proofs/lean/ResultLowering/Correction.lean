import ResultLowering.Readback

open Fallible
namespace ResultLowering

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

-- Tie both the debit check and the output to the Answer of the stage
-- selected from the observation. A refusal retains an affordable prefix
-- and produces no published slice.
structure Outcome (xs : Input) (b m : Nat) (a : Answer) : Prop where
  corresponds : a = encodeAnswer xs (typedRun xs)
  placement : ∃ w, a.value = .scalar w ∧ w < 2^63 ∧
    w % 4294967296 = (requested xs).length ∧
    w / 4294967296 =
      if (classify xs).valid then 1024 + xs.length + (classify xs).storage else 1024
  costs : fuel a.events = (classify xs).credits ∧ size a.events = need xs
  trace : Ordered b m a.events (settle b m a.events)
  ends : (settle b m a.events).pending = none ↔
    (classify xs).credits ≤ b ∧ need xs ≤ m
  output : publish xs.length b m a =
    if (classify xs).credits ≤ b ∧ need xs ≤ m then some (requested xs) else none
  frame : ∀ prior : List Nat, prior.length = 1024 + xs.length →
    let live := prior ++ heap (settle b m a.events).committed
    live.length ≤ 65536 ∧ live.take prior.length = prior ∧
    ∃ tail, prior ++ heap a.events = live ++ tail

theorem complete (xs : Input) (h : xs.length ≤ 4096) (b m) :
    Outcome xs b m (encodeAnswer xs (predict .aligned xs)) := by
  have cost := charges .aligned xs
  rw [space] at cost
  refine ⟨by rw [aligned],?_,cost,ordered _ _ _,?_,observation xs h b m,?_⟩
  · refine ⟨_,rfl,feasible_word xs .aligned h,?_,packed_address xs⟩
    rw [pack_length,corrected_output]
  · simp only [encodeAnswer,completed,Fits,cost.1,cost.2]
  intro prior len
  dsimp only [encodeAnswer]
  obtain ⟨r,hr⟩ := prefix_of_run b m (predict .aligned xs).trace
  have rest := congrArg heap hr
  rw [show ∀ u v, heap (u ++ v) = heap u ++ heap v from by
    intros; simp [heap,List.flatMap_append]] at rest
  have bound := one_page xs .aligned h
  rw [rest,List.length_append] at bound
  refine ⟨by rw [List.length_append]; omega,List.take_left,heap r,?_⟩
  rw [rest,List.append_assoc]

structure Correction (o : Order) (old fresh : Rows) : Prop where
  prior : Counterexample o old
  checked : verifies o fresh (dependencies o .aligned) = true
  unchanged : old.take 2 = fresh.take 2
  noReuse : ∀ s, s ≠ dependencies o .aligned → verifies o fresh s = false
  stale : verifies o fresh (dependencies o .actual) = false
  stages : ∀ stage (xs : Input), xs.length ≤ 4096 →
    ∃ a, denote o fresh stage xs = some a ∧ ∀ b m, Outcome xs b m a
  outside : ∀ stage (xs : Input), xs.length > 4096 → denote o fresh stage xs = none

theorem correct {o old fresh}
    (prior : recognizes o .actual old = true)
    (candidate : recognizes o .aligned fresh = true) : Correction o old fresh := by
  have oldEq : old = image o .actual := of_decide_eq_true prior
  have newEq : fresh = image o .aligned := of_decide_eq_true candidate
  have ok : verifies o fresh (dependencies o .aligned) = true :=
    verified_iff.mpr ⟨newEq,rfl⟩
  have reject (s) (diff : s ≠ dependencies o .aligned) : verifies o fresh s = false :=
    Bool.eq_false_iff.mpr fun pass => diff (verified_iff.mp pass).2
  refine ⟨negative prior,ok,by rw [oldEq,newEq]; rfl,reject,reject _ ?_,?_,?_⟩
  · exact fun eq => different o (congrArg Dependencies.subject eq)
  · intro stage xs h
    refine ⟨_,?_,complete xs h⟩
    rw [aligned]
    exact (positive ok stage xs h).1
  intro stage xs h
  exact if_pos h

-- Both orderings must produce the same complete answer and hence
-- the same readback or first unpaid action at every pair of budgets.
theorem agreement {o u a b c d} (x : Correction o a b) (y : Correction u c d)
    (s t) (xs : Input) (h : xs.length ≤ 4096) :
    denote o b s xs = denote u d t xs := by
  obtain ⟨v,hv,q⟩ := x.stages s xs h
  obtain ⟨w,hw,r⟩ := y.stages t xs h
  rw [hv,hw,(q 0 0).corresponds,(r 0 0).corresponds]

-- An independent cost table mentions only the source input. Its first
-- malformed digit determines how many call and allocation requests occur.
def required : Input → Nat × Nat
  | a::b::_ =>
    if ¬ decimal a.val then (3,12)
    else if ¬ decimal b.val then (5,24)
    else (7,37)
  | _ => (0,0)

theorem tariff (xs) :
    required xs = ((classify xs).credits,need xs) := by
  match xs with
  | [] | [_] => rfl
  | a::b::_ =>
    by_cases ha : decimal a.val <;> by_cases hb : decimal b.val <;>
      simp [required,classify,need,requested,ha,hb,Route.credits,Route.storage]

theorem result {o old fresh} (ok : Correction o old fresh)
    (s) (xs : Input) (h : xs.length ≤ 4096) (b m : Nat) :
    (denote o fresh s xs).bind (publish xs.length b m) =
      if (required xs).1 ≤ b ∧ (required xs).2 ≤ m then some (requested xs) else none := by
  obtain ⟨a,ha,spec⟩ := ok.stages s xs h
  rw [ha,tariff]
  exact (spec b m).output

end ResultLowering
