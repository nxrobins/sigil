import RecursiveCalls.Rank

namespace RecursiveCalls
open Codec.Air
open DirectCalls

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

-- A successful derivation is valid at every greater call depth, for
-- every initial credit and every earlier history, including short runs.
theorem progress {g r} (h : certify g r = true) (depth : Nat) :
    ∀ n ≤ depth, Realizes (smaller g r n) (executeGroup g depth) := by
  induction depth with
  | zero =>
    intro n hn i x a row
    obtain ⟨⟨_,_,lt⟩,_⟩ := descent.mp row
    omega
  | succ depth ih =>
    intro n hn i x a row s
    obtain ⟨⟨k,atRank,lt⟩,call⟩ := descent.mp row
    obtain ⟨d,j,atId,hx,rank,_,_,_,checked⟩ := verified h call
    have : k = j := Option.some.inj (atRank.symm.trans rank)
    simp only [executeGroup,atId,activate,if_pos hx]
    exact compose (ih j (by omega)) _ _ (infer_complete checked) _

theorem exact_run {g r} (h : certify g r = true) {i x a k}
    (row : lookup g i x = some a) (rank : rankAt r i x = some k)
    {depth} (enough : k < depth) (s) : executeGroup g depth i x s = issue a s :=
  progress h depth depth (Nat.le_refl _) i x a (descent.mpr ⟨⟨k,rank,enough⟩,row⟩) s

theorem realizes {g r} (h : certify g r = true) :
    Realizes (lookup g) (executeGroup g 4096) := by
  intro i x a row
  obtain ⟨_,_,_,_,rank,lt,_⟩ := verified h row
  exact exact_run h row rank lt

theorem well_nested {g r} (h : certify g r = true) {i x a}
    (row : lookup g i x = some a) : Nested g a.events := by
  suffices ∀ n i x a, smaller g r n i x = some a → Nested g a.events by
    obtain ⟨_,k,_,_,rank,lt,_⟩ := verified h row
    exact this 4096 i x a (descent.mpr ⟨⟨k,rank,lt⟩,row⟩)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro j y b req
    obtain ⟨⟨k,rank,lt⟩,call⟩ := descent.mp req
    obtain ⟨_,m,_,_,hm,_,_,_,checked⟩ := verified h call
    have : k = m := Option.some.inj (rank.symm.trans hm)
    exact tree checked fun u v w sub => ⟨(descent.mp sub).2,ih m (by omega) u v w sub⟩

theorem resources {g r} (h : certify g r = true) {i x a}
    (row : lookup g i x = some a) : a.value < 2^63 ∧ due a.events ≤ 2048 := by
  obtain ⟨_,_,_,_,_,_,value,len,_⟩ := verified h row
  have := balanced (well_nested h row)
  exact ⟨value,by omega⟩

theorem funded_iff {g r} (h : certify g r = true) {i x a}
    (row : lookup g i x = some a) (s y t) :
    executeGroup g 4096 i x s = .ok y t ↔
      due a.events ≤ s.left ∧ y = a.value ∧ t = advance s a.events := by
  rw [realizes h i x a row,issue_iff]

theorem exhausted {g r} (h : certify g r = true) {i x a}
    (row : lookup g i x = some a) (s : Ledger) (low : s.left < due a.events) :
    Refusal a.events s (executeGroup g 4096 i x s) := by
  rw [realizes h i x a row]
  exact underfunded _ _ _ low

theorem safe {g r} (h : certify g r = true) {i x a}
    (row : lookup g i x = some a) (s) : executeGroup g 4096 i x s ≠ .fault := by
  by_cases low : s.left < due a.events
  · obtain ⟨_,_,_,_,_,_,eq⟩ := exhausted h row s low
    rw [eq]
    exact nofun
  rw [(funded_iff h row s a.value (advance s a.events)).mpr ⟨by omega,rfl,rfl⟩]
  exact nofun
end RecursiveCalls
