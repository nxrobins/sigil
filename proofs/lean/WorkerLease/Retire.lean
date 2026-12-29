import WorkerLease.Projection

namespace WorkerLease
open Functional.Wasm hiding Bytes Request header
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue
open WorkerStream

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {s t : Slot} {i : Nat} {xs : List Op}

theorem cannot_reopen (closed : accepting s.mode = false) (run : replay s xs = some t) :
    accepting t.mode = false := by
  induction xs generalizing s with
  | nil => simp [replay] at run; exact run ▸ closed
  | cons op ops ih =>
    obtain ⟨ok,tail⟩ := cons_iff.mp run
    apply ih _ tail
    cases op <;> simp [advance,accepting]
    all_goals first | exact closed | simp [enabled] at ok; simp [ok,accepting] at closed

theorem second_iff (s : Slot) (i : Nat) :
    (enabled s (.second i) = true ∧ i ∈ (advance s (.second i)).readers) ↔
      i ∈ s.guards ∧ i ∉ s.readers ∧ accepting s.mode = true := by
  cases h : accepting s.mode <;> simp [enabled,advance,h]

theorem closed_second (closed : accepting s.mode = false) :
    (advance s (.second i)).readers = s.readers ∧
    (advance s (.first i)).queued = s.queued ∧ events s (.second i) = [] := by
  simp [events,advance,closed]

theorem no_new_reader (closed : accepting s.mode = false) (run : replay s xs = some t) :
    ∀ i ∈ t.readers, i ∈ s.readers := by
  induction xs generalizing s with
  | nil => simp [replay] at run; simp [run]
  | cons op ops ih =>
    obtain ⟨ok,tail⟩ := cons_iff.mp run
    intro i mem
    have old := ih (cannot_reopen closed (one ok)) tail i mem
    cases op <;> simp [advance,closed] at old <;> first | exact old | exact List.mem_of_mem_erase old

theorem guard_persists (locked : i ∈ s.guards) (run : replay s xs = some t)
    (keep : Op.second i ∉ xs) : i ∈ t.guards := by
  induction xs generalizing s with
  | nil => simp [replay] at run; exact run ▸ locked
  | cons op ops ih =>
    obtain ⟨_,tail⟩ := cons_iff.mp run
    simp only [List.mem_cons,not_or] at keep
    apply ih _ tail keep.2
    cases op <;> simp [advance] <;> try first | exact locked | exact Or.inr locked
    simp only [Op.second.injEq] at keep
    exact (List.mem_erase_of_ne keep.1).mpr locked

theorem waiting_writer (locked : i ∈ s.guards) (run : replay s xs = some t)
    (keep : Op.second i ∉ xs) : enabled t .clear = false := by
  have mem := guard_persists locked run keep
  cases e : t.guards <;> simp [enabled,e] at mem ⊢

theorem reader_blocks (d : Endpoint) (owns : holds d i (project d s))
    (run : replay s xs = some t) (keep : Op.leave i ∉ xs) : enabled t .clear = false := by
  have mem := (live_reader (retained owns run keep)).1
  cases e : t.readers <;> simp [enabled,e] at mem ⊢

theorem drained_slot (d : Endpoint) (closed : s.mode = .retiring)
    (run : replay s xs = some t) (gone : t.mode = .cleared) :
    ∀ i ∈ s.readers, Op.leave i ∈ xs := by
  intro i mem
  by_contra missing
  have own : holds d i (project d s) := by simp [project,closed,holds,mem]
  exact (live_reader (retained own run missing)).2 gone

theorem fresh_slot (d : Endpoint) {other : Endpoint} {ids key}
    (closed : s.mode = .retiring)
    (next : Restart.History key (project d s) (.live other ids)) :
    generation d < generation other :=
  Restart.still_retired (g := generation d) next (by simp [project,closed,retired])

end WorkerLease
