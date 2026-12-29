import CodecLoops.Funded
import CodecLoops.Partial

namespace Codec.Loops
open Air

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def final (t : Kind) (xs : Array Byte) (b : Nat) :=
  reached t.tool xs b (clock t xs.size)

-- Exhaustion has no exposed payload. Its private allocation is observable
-- in this model and contains exactly the prefix written before refusal.
structure Refused (t : Kind) (xs : Array Byte) (b : Nat) (s : State) : Prop where
  stopped : s.phase = .exhausted
  hidden : readResult s = none
  credit : s.world.credit = 0
  trace : s.world.log = .refused :: strip (cost t xs.size-b) (history t xs)
  buffer : ∃ front : Bytes, (∃ tail, format xs.toList = front ++ tail) ∧
    s.world.log.filterMap alloc = [(delta xs,capacity xs)] ∧
    s.world.log.filterMap output = (cells (delta xs) front).reverse ∧
    s.world.output = some (filled front (capacity xs))

theorem exhausted {xs : Array Byte} (t : Kind) (hx : xs.size ≤ 4096)
    {b : Nat} (low : b < cost t xs.size) : Refused t xs b (final t xs b) := by
  have le := Nat.le_refl (cost t xs.size)
  have trace : (final t xs (cost t xs.size)).world.log = history t xs :=
    congrArg Store.log (funded t hx le).2.2.2
  unfold final at trace
  have actual := (complete_order t xs).2.2.2.2
  obtain ⟨stop,none,partialOut⟩ := lower_output le low trace
  have due : b < spent (reached t.tool xs (cost t xs.size) (clock t xs.size)).world.log := by
    rwa [trace,actual]
  obtain ⟨_,credit,ordered⟩ := first_unpaid _ _ _ _ _ (Nat.le_of_lt low) due
  rw [trace,actual] at ordered
  exact ⟨stop,none,credit,ordered,partialOut⟩

theorem halted (t : Kind) {xs : Array Byte} (hx : xs.size ≤ 4096) (b : Nat) :
    (∃ v, (final t xs b).phase = .done v) ∨ (final t xs b).phase = .exhausted := by
  rcases show cost t xs.size ≤ b ∨ b < cost t xs.size by omega with h|h
  · exact .inl ⟨_,(funded t hx h).2.1⟩
  · exact .inr (exhausted t hx h).stopped

theorem later {u : Tool} {xs : Array Byte} {b j k : Nat} (le : j ≤ k) :
    Align (reached u xs b j) (reached u xs b k) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  unfold reached
  generalize begin xs b = s
  induction j generalizing s with
  | zero => simp only [Nat.zero_add,run]; exact runTrace ..
  | succ j ih => rw [Nat.succ_add]; simp only [run]; exact ih _

theorem on_time (t : Kind) {xs : Array Byte} (hx : xs.size ≤ 4096)
    {b : Nat} (paid : cost t xs.size ≤ b) (k : Nat) :
    Closed (reached t.tool xs b k) ↔ clock t xs.size ≤ k := by
  have result := funded t hx paid
  constructor
  · intro stop
    apply Classical.byContradiction
    intro early
    have e := (later (k := clock t xs.size-1) (by omega)).stopped stop
    exact stop 9 (by rw [← e]; exact result.1)
  intro late
  have endClosed : Closed (final t xs b) := by
    intro i
    unfold final
    rw [result.2.1]; simp
  rw [(later late).stopped endClosed]
  exact endClosed

theorem result_iff (t : Kind) {xs : Array Byte} (hx : xs.size ≤ 4096)
    (b k : Nat) (ys : Bytes) :
    readResult (reached t.tool xs b k) = some ys ↔
      cost t xs.size ≤ b ∧ clock t xs.size ≤ k ∧ ys = format xs.toList := by
  have stop : Closed (final t xs b) := by
    intro i
    rcases halted t hx b with ⟨v,p⟩|p <;> rw [p] <;> simp
  constructor
  · intro h
    have now : Closed (reached t.tool xs b k) := by
      intro i eq
      simp [readResult,eq] at h
    have same : reached t.tool xs b k = final t xs b := by
      rcases Nat.le_total k (clock t xs.size) with le|le
      · exact ((later le).stopped now).symm
      exact (later le).stopped stop
    rw [same] at h
    rcases show cost t xs.size ≤ b ∨ b < cost t xs.size by omega with paid|low
    · exact ⟨paid,(on_time t hx paid k).mp now,
        Option.some.inj (h.symm.trans (funded t hx paid).2.2.1)⟩
    rw [(exhausted t hx low).hidden] at h
    contradiction
  rintro ⟨paid,late,rfl⟩
  rw [(later late).stopped stop]
  exact (funded t hx paid).2.2.1

end Codec.Loops
