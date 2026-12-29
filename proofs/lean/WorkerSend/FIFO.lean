import WorkerSend.Writer

namespace WorkerSend
open Functional.Wasm hiding Bytes Request header invoke
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue WorkerStream WorkerProcess

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
open WorkerStartup

/-- The earlier successful FIFO has no separate buffer inside stdout.
    Model one possible writer producing those bytes, with a final
    successful flush at closure. This projection does not identify
    runtime syscall boundaries or sizes of internal buffered writes. -/
def extract : Action → List Event
  | .write n _ => [.write n]
  | .retryWrite _ => [.interrupted]
  | .closeWrite => [.flush true]
  | .fault => [.fault]
  | _ => []

def emitted (q : WorkerStream.Queue) : Writer :=
  ⟨q.source,buffer q ++ q.pending,if q.closed then .flushed else .sending⟩

theorem visible_step {q q' : WorkerStream.Queue} {a : Action}
    (h : attempt .response q a = .ok q') :
    applyAll (emitted q) (extract a) = emitted q' := by
  cases a <;> simp only [attempt] at h <;> (try split_ifs at h) <;> cases h <;>
    simp_all [emitted,extract,applyAll,step,buffer,collect,List.append_assoc]
  all_goals grind

theorem visible_run {q q' : WorkerStream.Queue} {xs}
    (h : play .response q xs = .ok q') :
    applyAll (emitted q) (xs.flatMap extract) = emitted q' := by
  induction xs generalizing q with
  | nil => cases h; rfl
  | cons a as ih =>
    unfold play at h
    cases ha : attempt .response q a <;> rw [ha] at h <;> try contradiction
    rw [List.flatMap_cons,append,visible_step ha]
    exact ih h

theorem formed {b : Bytes} {xs q} (h : play .response {source := b} xs = .ok q) :
    send b (xs.flatMap extract) = emitted q := visible_run h

theorem closed {b : Bytes} {s : Schedule} {parts}
    (h : channel .response b s = .ok parts) :
    send b (s.actions.flatMap extract) = ⟨[], b, .flushed⟩ := by
  rw [formed ((channel_iff ..).mp h).2.2]
  simp [emitted,buffer,(faithful h).1]

theorem during {b : Bytes} {s : Schedule} {parts}
    (h : channel .response b s = .ok parts) {xs} (pre : xs <+: s.actions) :
    ∃ q, play .response {source := b} xs = .ok q ∧
      send b (xs.flatMap extract) = emitted q ∧
      buffer q <+: (emitted q).accepted ∧ (emitted q).accepted <+: b := by
  obtain ⟨ys,rfl'⟩ := pre
  have full := ((channel_iff ..).mp h).2.2
  rw [← rfl'] at full
  have split : ∀ z : WorkerStream.Queue, ∀ as' : List Action,
      play .response z (as' ++ ys) = .ok ⟨[],[],parts,true⟩ →
      ∃ q, play .response z as' = .ok q := by
    intro z as'
    induction as' generalizing z with
    | nil => exact fun _ => ⟨z,rfl⟩
    | cons a as ih =>
      intro ok
      simp only [List.cons_append,play] at ok ⊢
      cases eq : attempt .response z a <;> rw [eq] at ok <;> try contradiction
      exact ih _ ok
  obtain ⟨q,run⟩ := split _ _ full
  refine ⟨q,run,formed run,⟨q.pending,rfl⟩,?_⟩
  rw [← formed run]
  exact ⟨_,(exact_run ..).1⟩

end WorkerSend
