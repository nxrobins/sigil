import WorkerLease.Window

namespace WorkerLease
open Functional.Wasm hiding Bytes Request header
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue
open WorkerStream

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Witness earlier successful operations on the same allocation. This
    uses the full successful schedule, not just the abstract reader list. -/
def HistoryOf (s : Slot) (xs : List Op) : Prop :=
  (∀ i ∈ s.strong, [.upgrade i].Sublist xs) ∧
  (∀ i ∈ s.queued, [.upgrade i,.first i].Sublist xs) ∧
  (∀ i ∈ s.guards, [.upgrade i,.first i,.lock i].Sublist xs) ∧
  ∀ i ∈ s.readers, [.upgrade i,.first i,.lock i,.second i].Sublist xs

theorem remember {s : Slot} {xs} {op} (history : HistoryOf s xs) (ok : enabled s op = true) :
    HistoryOf (advance s op) (xs ++ [op]) := by
  have keep := fun {ys : List Op} (h : ys.Sublist xs) =>
    h.trans (List.sublist_append_left xs [op])
  obtain ⟨up,wait,guard,reader⟩ := history
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    apply Or.elim (show i ∈ s.strong ∨ op = .upgrade i by
      cases op <;> simp [advance] at hi ⊢ <;> grind [List.mem_of_mem_erase])
    · exact fun h => keep (up i h)
    · rintro rfl; exact List.sublist_append_right _ _
  · intro i hi
    have : i ∈ s.queued ∨ op = .first i := by
      cases op <;> simp [advance] at hi ⊢ <;> grind [List.mem_of_mem_erase]
    rcases this with h|rfl
    · exact keep (wait i h)
    · exact (up i (by simpa [enabled] using ok)).append_right [.first i]
  · intro i hi
    have : i ∈ s.guards ∨ op = .lock i := by
      cases op <;> simp [advance] at hi ⊢ <;> grind [List.mem_of_mem_erase]
    rcases this with h|rfl
    · exact keep (guard i h)
    · exact (wait i (by simpa [enabled] using ok)).append_right [.lock i]
  · intro i hi
    have : i ∈ s.readers ∨ op = .second i := by
      cases op <;> simp [advance] at hi ⊢ <;> grind [List.mem_of_mem_erase]
    rcases this with h|rfl
    · exact keep (reader i h)
    · simp [enabled] at ok
      exact (guard i ok.1).append_right [.second i]

theorem history_of {s t : Slot} {xs ys} (history : HistoryOf s xs)
    (run : replay s ys = some t) : HistoryOf t (xs ++ ys) := by
  induction ys generalizing xs s with
  | nil =>
    simp [replay] at run
    simpa [← run] using history
  | cons op ops ih =>
    obtain ⟨ok,tail⟩ := cons_iff.mp run
    simpa using ih (remember history ok) tail

theorem admission_order {w : Window} {key gen} (recorded : w.Recorded key gen) :
    [.upgrade w.id,.first w.id,.lock w.id].Sublist w.arrival := by
  have h := history_of (xs := []) (by simp [HistoryOf]) recorded.reach
  exact h.2.2.1 w.id (by have := recorded.guard; simp [enabled] at this; exact this.1)

end WorkerLease
