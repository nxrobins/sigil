import ParserSecurity.Visibility

namespace ParserSecurity
open Fallible ResultWasm

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def history (xs : Input) (ram : RAM) (ts : List Tick) :=
  replay (page ram xs (fresh xs)) ts

theorem observations {o xs b m q ts t} (lim : xs.length ≤ 4096)
    (pre : Prefix o xs b m q ts t) (a b' : RAM) :
    history xs a ts = history xs b' ts := by
  have valid : Valid xs (start o .aligned xs).arena := initial lim
  unfold history
  rw [show fresh xs = (start o .aligned xs).arena from rfl,
    loaded pre.walk valid,loaded pre.walk valid]
  exact List.map_congr_left fun tick ht =>
    same_observation ((enforce lim pre).every tick ht) a b'

def upcoming (o : Order) (xs : Input) (b m : Nat) (s : State) (ram : RAM) :=
  (next o xs b m s).map (observe xs ram)

theorem frontier_equal {o xs s b m} (f : Frontier o xs s b m) (a c : RAM) :
    upcoming o xs b m s a = upcoming o xs b m s c := by
  unfold upcoming
  rcases f with ⟨finished,_⟩|⟨_,_,_,_,eq,safe,_⟩
  · rw [finished]; rfl
  · rw [eq,Option.map_some,Option.map_some,same_observation safe a c]

-- The two pages can differ arbitrarily outside the initialized regions.
-- Neither a choice of traces nor an equality of outputs is a premise.
theorem equal_clock {o xs b m q ts s q' ts' s'} (lim : xs.length ≤ 4096)
    (left : Prefix o xs b m q ts s) (right : Prefix o xs b m q' ts' s')
    (clock : ts.length = ts'.length) (a c : RAM) :
    ts = ts' ∧ q = q' ∧ s = s' ∧ b-spent q = b-spent q' ∧ m-held q = m-held q' ∧
    history xs a ts = history xs c ts' ∧
    upcoming o xs (b-spent q) (m-held q) s a = upcoming o xs (b-spent q') (m-held q') s' c ∧
    ∀ i, 1024 ≤ i → i < cursor xs s.arena →
      ts.foldl Tick.update (page a xs (fresh xs)) i =
        ts'.foldl Tick.update (page c xs (fresh xs)) i := by
  have same := left.walk.same right.walk (by rwa [left.walk.length,right.walk.length] at clock)
  obtain ⟨rfl,rfl,rfl⟩ := same
  have law := enforce lim left
  refine ⟨rfl,rfl,rfl,rfl,rfl,observations lim left a c,frontier_equal law.edge a c,?_⟩
  intro i lo hi
  rw [law.applied,law.applied]
  exact page_equal _ _ _ _ lo hi

-- Include the rejected call exactly once, with the pre-call balances.
def attempts (ts : List Tick) (s : State) : Option Signal → List Tick
  | none => ts
  | some e => ts ++ [denial s e]

structure Run (o : Order) (xs : Input) (b m : Nat) (q : Tape) (ts : List Tick)
    (s : State) (p : Option Signal) : Prop where
  walk : Walk o xs (start o .aligned xs) q ts s
  metered : Metered o .aligned xs b m (start o .aligned xs) q s p

theorem Run.pre {o xs b m q ts s p} (run : Run o xs b m q ts s p) :
    Prefix o xs b m q ts s := by
  obtain ⟨_,_,cash,room,_⟩ := run.metered.cut q.length
  rw [List.take_length] at cash room
  exact ⟨run.walk,cash,room⟩

theorem Run.exact {o xs b m q ts s p} (run : Run o xs b m q ts s p)
    (lim : xs.length ≤ 4096) :
    q = paid .aligned xs b m ∧ p = pending .aligned xs b m ∧ Simulation o .aligned xs b m s := by
  obtain ⟨_,sim⟩ := simulation o .aligned xs lim b m
  obtain ⟨rfl,rfl,rfl⟩ := sim.run.unique run.metered
  exact ⟨rfl,rfl,sim⟩

theorem Run.refused {o xs b m q ts s e} (run : Run o xs b m q ts s (some e))
    (lim : xs.length ≤ 4096) :
    next o xs (b-spent q) (m-held q) s = some (denial s e) ∧
    Protected o xs (denial s e) ∧ Insufficient s e (b-spent q) (m-held q) ∧
    (attempts ts s (some e)).length ≤ 202 ∧ publish xs s (some e) = none := by
  obtain ⟨⟨t,step⟩,no⟩ := run.metered.blocked
  have law := enforce lim run.pre
  obtain ⟨ok,why⟩ := protected_denial step law.valid no
  obtain ⟨_,full⟩ := exists_walk (execution o .aligned xs lim)
  have bound := Nat.le_trans (full_length (run.walk.advance step) full) (work_bound xs)
  refine ⟨?_,ok,why,?_,rfl⟩
  · rw [next_step step,spent,held,if_neg no]
  · simpa only [attempts,List.length_append,List.length_singleton,law.length] using bound

theorem complete_observations {o xs b m q ts t p} (lim : xs.length ≤ 4096)
    (run : Run o xs b m q ts t p) (a c : RAM) :
    let all := attempts ts t p
    (∀ tick ∈ all, Protected o xs tick) ∧ all.length ≤ 202 ∧
    all.foldl Tick.update (page a xs (fresh xs)) = page a xs t.arena ∧
    history xs a all = history xs c all := by
  have law := enforce lim run.pre
  have agree := observations lim run.pre a c
  cases p with
  | none => exact ⟨law.every,law.bounded,law.applied a,agree⟩
  | some e =>
    obtain ⟨_,safe,_,bound,_⟩ := run.refused lim
    refine ⟨?_,bound,?_,?_⟩
    · simp only [attempts,List.mem_append,List.mem_singleton]
      rintro tick (h|rfl)
      · exact law.every _ h
      · exact safe
    · simp only [attempts,List.foldl_append,law.applied]; rfl
    · have snoc (ram : RAM) (u : List Tick) (tick : Tick) :
          replay ram (u ++ [tick]) =
            replay ram u ++ [(tick,fetch (u.foldl Tick.update ram) tick.action)] := by
        induction u generalizing ram with
        | nil => rfl
        | cons head tail ih => simp only [List.cons_append,replay,List.foldl_cons,ih]
      simp only [history,attempts,snoc,law.applied]
      unfold history at agree
      rw [agree]
      exact congrArg (fun x => _ ++ [x]) (same_observation safe a c)

-- Success quantifies each run's initial budgets and its own completion
-- length separately. The residual balances are local to each invocation.
theorem success_agreement {o xs b m q ts t b' m' q' ts' t'} (lim : xs.length ≤ 4096)
    (left : Run o xs b m q ts t none) (right : Run o xs b' m' q' ts' t' none) (a c : RAM) :
    t = t' ∧ q = q' ∧ ts = ts' ∧ history xs a ts = history xs c ts' ∧
    publish xs t none = publish xs t' none ∧
    (b-spent q) + spent q = b ∧ (b'-spent q') + spent q' = b' ∧
    (m-held q) + held q = m ∧ (m'-held q') + held q' = m' := by
  obtain ⟨_,lp,l⟩ := left.exact lim
  obtain ⟨_,rp,r⟩ := right.exact lim
  have tl := l.returned lp.symm
  have tr := r.returned rp.symm
  have x := left.walk
  have y := right.walk
  rw [tl] at x
  rw [tr] at y
  have clock := Nat.le_antisymm (full_length x y) (full_length y x)
  obtain ⟨rfl,rfl,rfl⟩ := left.walk.same right.walk clock
  have one := (enforce lim left.pre).funds
  have two := (enforce lim right.pre).funds
  exact ⟨rfl,rfl,rfl,observations lim left.pre a c,rfl,one.1,two.1,one.2,two.2⟩

end ParserSecurity
