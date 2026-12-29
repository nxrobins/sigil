import CodecDecode.Budget

namespace Codec.Decoders
open Air Loops

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem exactTime (t : Kind) {xs : Array Byte} (hx : xs.size ≤ 5464)
    {b : Nat} (enough : chargeDue t xs ≤ b) (k : Nat) :
    Closed (reached (tool t) xs b k) ↔ endTime t xs ≤ k := by
  have actual := paid t hx enough
  constructor
  · intro halt
    apply Classical.byContradiction
    intro early
    unfold endTime at early
    have eq := (later (k := (plan t xs).steps) (by omega)).stopped halt
    exact halt _ (by rw [←eq]; exact actual.live)
  intro late
  have done : Closed (doneAt t xs b) := by
    intro i
    rw [actual.done]; simp
  rw [(later late).stopped done]
  exact done

theorem exactResult (t : Kind) {xs : Array Byte} (hx : xs.size ≤ 5464)
    (b k : Nat) (ys : Bytes) :
    readResult (reached (tool t) xs b k) = some ys ↔
      chargeDue t xs ≤ b ∧ endTime t xs ≤ k ∧ ys = result xs := by
  have halt : Closed (doneAt t xs b) := by
    intro i
    rcases stops t hx b with ⟨v,e⟩|e <;> rw [e] <;> simp
  constructor
  · intro h
    have now : Closed (reached (tool t) xs b k) := by
      intro i eq
      simp [readResult,eq] at h
    have same : reached (tool t) xs b k = doneAt t xs b := by
      rcases Nat.le_total k (endTime t xs) with le|le
      · exact ((later le).stopped now).symm
      exact (later le).stopped halt
    rw [same] at h
    by_cases ok : chargeDue t xs ≤ b
    · exact ⟨ok,(exactTime t hx ok k).mp now,
        Option.some.inj (h.symm.trans (paid t hx ok).read)⟩
    rw [(unpaid t hx (by omega : b < chargeDue t xs)).hidden] at h
    contradiction
  rintro ⟨ok,late,rfl⟩
  rw [(later late).stopped halt]
  exact (paid t hx ok).read

def observe (t : Kind) (xs : Array Byte) (b k i : Nat) :=
  cut (real (tool t)) (entry (tool t)).meter (reached (tool t) xs b k) i

structure Safe (t : Kind) (xs : Array Byte) (b k : Nat) (s : State) : Prop where
  permissions : Allowed (tool t) xs b s.world
  progress : s.phase ≠ .fault ∧ s.phase ≠ .noSpace
  order : ∃ d, (doneAt t xs b).world.log = d ++ s.world.log
  memory : s.world.output = image (delta xs) s.world.log
  visible : ∀ ys, readResult s = some ys ↔
    chargeDue t xs ≤ b ∧ endTime t xs ≤ k ∧ ys = result xs

theorem allCuts (t : Kind) {xs : Array Byte} (hx : xs.size ≤ 5464) (b k i : Nat) :
    Safe t xs b k (observe t xs b k i) := by
  obtain ⟨f,n,_,h⟩ := never_failed (n := endTime t xs) (stops t hx b) k i
  refine ⟨every_prefix ..,⟨f,n⟩,h,memory_prefix ..,fun ys => ?_⟩
  rw [←exactResult t hx b k ys]
  unfold observe cut
  split <;> try rfl
  split <;> try rfl
  rw [expose_fold]

end Codec.Decoders
