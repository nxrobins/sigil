import WorkerSend.FIFO

namespace WorkerSend
open Functional.Wasm hiding Bytes Request header invoke
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue WorkerStream WorkerProcess

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
open WorkerStartup

theorem success_step (s : Writer) (e) (live : s.phase = .sending) :
    (step s e).phase = .flushed ↔ e = .flush true ∧ s.rest = [] := by
  cases e <;> simp only [step,live,ne_eq,not_true_eq_false,if_false] <;>
    (try split_ifs) <;> simp_all [fail]
  grind

theorem success_origin (s : Writer) (xs) (live : s.phase = .sending)
    (done : (applyAll s xs).phase = .flushed) :
    ∃ before after, xs = before ++ .flush true :: after ∧
      (applyAll s before).phase = .sending ∧ (applyAll s before).rest = [] := by
  induction xs generalizing s with
  | nil => simp [applyAll,live] at done
  | cons e es ih =>
    rw [applyAll] at done
    by_cases active : (step s e).phase = .sending
    · obtain ⟨b,a,rfl,h⟩ := ih _ active done
      exact ⟨e::b,a,rfl,h⟩
    · rw [stopped _ _ active] at done
      obtain ⟨rfl,ready⟩ := (success_step _ _ live).mp done
      exact ⟨[],es,rfl,live,ready⟩

theorem success_iff (b : Bytes) (xs) :
    (send b xs).phase = .flushed ↔
      ∃ before after, xs = before ++ .flush true :: after ∧
        send b before = ⟨[],b,.sending⟩ := by
  constructor
  · intro ok
    obtain ⟨a,c,rfl,phase,empty⟩ := success_origin (start b) xs rfl ok
    have bytes := (exact_run b a).1
    refine ⟨a,c,rfl,?_⟩
    change (send b a).rest = [] at empty
    change (send b a).phase = .sending at phase
    rw [empty,List.append_nil] at bytes
    generalize hx : send b a = w at *
    cases w
    simp_all
  · rintro ⟨a,c,rfl,ready⟩
    unfold send at *
    rw [append,ready,applyAll,stopped _ _ (by simp [step])]
    simp [step]

/-- A wait may be lost or report a killed process. A normal main return
    gets its status from the checked child and sender, never the parent. -/
inductive ExitKind where
  | main | killed | lost
deriving DecidableEq

def waited (k : ExitKind) (w : Writer) : Option Bool :=
  match k with
  | .main => some (w.phase == .flushed)
  | .killed => some false
  | .lost => none

def observe (f : Flight) (k : ExitKind) (s : Writer) : Flight :=
  {f with primary := {f.primary with waited := waited k s}}

theorem zero_iff (f k s) :
    (observe f k s).primary.waited = some true ↔ k = .main ∧ s.phase = .flushed := by
  cases k <;> simp [observe,waited]

theorem required_exit {os f} (ok : Reaped os (Flight.wait f)) :
    f.primary.waited = some true := by
  simpa [Flight.wait] using ok.2.2.2.2.2.1

theorem unchanged {f : Flight} {s : Writer} (good : f.primary.waited = some true)
    (done : s.phase = .flushed) : observe f .main s = f := by
  simp [observe,waited,done,← good]

def parent (os f k s) (r : WorkerRead.Record) :=
  conclude os (observe f k s) (WorkerRead.plain r.snapshot)

theorem bad_exit (os f k s r)
    (bad : k ≠ .main ∨ s.phase ≠ .flushed) :
    (parent os f k s r).outcome = .failed ∨
    (parent os f k s r).outcome = .deadline := by
  have nz : (observe f k s).primary.waited ≠ some true :=
    fun ok => by have := (zero_iff ..).mp ok; tauto
  unfold parent
  cases WorkerRead.plain r.snapshot with
  | received bs => exact no_zero_exit _ nz
  | failed => exact Or.inl rfl
  | deadline => exact Or.inr rfl

theorem timeout (os f k s) (r : WorkerRead.Record) (expired : r.snapshot.reason = WorkerRead.Stop.timeout) :
    parent os f k s r = ⟨.deadline,[],dropped os (observe f k s).primary,false⟩ := by
  simp [parent,WorkerRead.plain,expired,conclude,abandon]

end WorkerSend
