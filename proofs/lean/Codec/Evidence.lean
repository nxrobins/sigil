import Codec.Budget

namespace Codec.Air

theorem sufficient (t : Tool) (xs : Array Byte) (k high low : Nat) (le : low ≤ high)
    (enough : spent (reached t xs high k).world.log ≤ low) :
    reached t xs low k = reduced (high-low) (reached t xs high k) := by
  have h := comparison t xs k high low le
  have cap : (reached t xs high k).world.credit + spent (reached t xs high k).world.log = high := by
    unfold reached
    rw [agree]
    exact (run_ok _ _ _ (t := t) (xs := xs) (b := high) (by simp [Allowed,begin,spent])).2.1
  exact (if_pos (show high-low ≤ (reached t xs high k).world.credit by omega)).mp h

-- Keep the algorithm theorem and the projection theorem explicitly
-- separate until the loop invariants connect entry code to Tool.compute.
structure Evidence (t : Tool) (c : Capture) : Prop where
  algorithm : ∀ xs, Meets t.encoder xs (t.compute xs)
  resultSize : ∀ xs, (t.compute xs).length ≤ t.space xs.length
  endpoint : ∀ xs : Bytes, xs.length ≤ t.limit →
    1024 + xs.length + t.space xs.length ≤ 65536
  link : Linked t c
  calls : real t = spec t
  blocks : ∀ s k, run (real t) false (entry t).meter k s =
    run (spec t) true (entry t) k s
  cuts : ∀ s k i b,
    let a := run (spec t) true (entry t) k s
    let m := run (real t) false (entry t).meter k s
    Explained (spec t) a b ((b.meter.ops.take i).foldl (perform (real t) false) m)
  safe : ∀ xs budget k n,
    Allowed t xs budget (cut (real t) (entry t).meter (reached t xs budget k) n).world
  budgets : ∀ xs k high low, low ≤ high →
    let s := reached t xs high k
    let u := reached t xs low k
    if spent s.world.log ≤ low then u = reduced (high-low) s
    else u.phase = .exhausted ∧ u.world.credit = 0 ∧
      u.world.log = .refused :: strip (spent s.world.log-low) s.world.log

theorem sound {t c} (h : matchesCode t c = true) : Evidence t c := by
  refine ⟨contract t,fits t,fun xs hx => (capacity t xs hx).2.2,link h,agree t,
    substitution t,cuts t,every_prefix t,?_⟩
  intro xs k high low le
  dsimp only
  split
  · exact sufficient t xs k high low le ‹_›
  · exact first_unpaid t xs k high low le (by omega)

end Codec.Air
