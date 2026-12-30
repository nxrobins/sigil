import ParserSecurity.Outcome
import CompilationIdentity.Join

namespace ParserSecurity
open Fallible ResultWasm

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

-- The quantifiers range over the actual steps of the decoded guest model.
-- Equality of the Public input is shared by construction. Hidden backing
-- bytes may vary, as may the initial budgets in the successful-run result.
structure Security (o : Order) (xs : Input) : Prop where
  totality : ∀ b m, ∃ q ts s p, Run o xs b m q ts s p
  progress : ∀ b m, 7 ≤ b → 37 ≤ m → ∃ q ts s, Run o xs b m q ts s none ∧ Output xs ts s
  cover : ∀ b m q s p, Metered o .aligned xs b m (start o .aligned xs) q s p →
    ∃ ts, Run o xs b m q ts s p
  allPrefixes : ∀ b m q ts s, Prefix o xs b m q ts s → Enforced o xs b m q ts s
  everyRun : ∀ b m q ts s p, Run o xs b m q ts s p →
    Outcome o xs b m q ts s p ∧
    ∀ a c, (∀ tick ∈ attempts ts s p, Protected o xs tick) ∧
      (attempts ts s p).length ≤ 202 ∧
      (attempts ts s p).foldl Tick.update (page a xs (fresh xs)) = page a xs s.arena ∧
      history xs a (attempts ts s p) = history xs c (attempts ts s p)
  publicRuns : ∀ b m q ts s b' m' q' ts' s', Run o xs b m q ts s none →
    Run o xs b' m' q' ts' s' none → ∀ a c,
    s = s' ∧ q = q' ∧ ts = ts' ∧ history xs a ts = history xs c ts' ∧
    publish xs s none = publish xs s' none ∧
    (b-spent q) + spent q = b ∧ (b'-spent q') + spent q' = b' ∧
    (m-held q) + held q = m ∧ (m'-held q') + held q' = m'
  alignedClock : ∀ b m q ts s q' ts' s', Prefix o xs b m q ts s →
    Prefix o xs b m q' ts' s' → ts.length = ts'.length → ∀ a c,
    ts = ts' ∧ q = q' ∧ s = s' ∧ b-spent q = b-spent q' ∧ m-held q = m-held q' ∧
      history xs a ts = history xs c ts' ∧
      upcoming o xs (b-spent q) (m-held q) s a = upcoming o xs (b-spent q') (m-held q') s' c ∧
      ∀ i, 1024 ≤ i → i < cursor xs s.arena →
        ts.foldl Tick.update (page a xs (fresh xs)) i =
          ts'.foldl Tick.update (page c xs (fresh xs)) i

theorem secure (o : Order) (xs : Input) (lim : xs.length ≤ 4096) : Security o xs := by
  refine ⟨total o xs lim,fun _ _ => funded o xs lim,?_,fun _ _ _ _ _ => enforce lim,
    fun _ _ _ _ _ _ run => ⟨outcome run lim,complete_observations lim run⟩,
    fun _ _ _ _ _ _ _ _ _ _ => success_agreement lim,fun _ _ _ _ _ _ _ _ => equal_clock lim⟩
  intro b m q s p h
  obtain ⟨ts,w⟩ := exists_walk h.path
  exact ⟨ts,w,h⟩

open CompilationIdentity

structure Certified (p : Policy) (r : Snapshot) : Prop where
  image : Checked p.order .aligned r.stages r.inner
  tool : ((exports p.order).filter (fun e => e.1 == "tool__tool_main")) =
    [("tool__tool_main",.func (entryIndex p.order))]
  executions : ∀ xs : Input, xs.length ≤ 4096 → Security p.order xs

theorem guest {p r} (h : functionCheck p r = true) : Certified p r := by
  have matchGuest := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).1
  exact ⟨sound matchGuest,(selected p.order).2.2,secure p.order⟩

theorem combined {p s r} (h : check p s r = true) :
    Joined p s r ∧ Certified p r ∧ r.entry = entryIndex p.order := by
  have result := CompilationIdentity.join h
  exact ⟨result,guest (checked.mp h).1.2,result.policy.2.2.2.2.2.2.2.1⟩

end ParserSecurity
