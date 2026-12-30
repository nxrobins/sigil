import WorkerSend.Exit

namespace WorkerSend
open Functional.Wasm hiding Bytes Request header invoke
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue WorkerStream WorkerProcess

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
open WorkerStartup

/-- Before a successful flush, only a prefix of the accepted bytes may
    be visible. A successful flush contributes the whole sequence to
    the reliable FIFO. This does not assert when the parent will read it. -/
def visible (s : Writer) (n : Nat) :=
  if s.phase = .flushed then s.accepted else s.accepted.take n

theorem visible_prefix (b es n) : visible (send b es) n <+: b := by
  have pre : (send b es).accepted <+: b := ⟨_,(exact_run ..).1⟩
  unfold visible
  split
  · exact pre
  · exact (List.take_prefix ..).trans pre

/-- The parent can observe EOF for a partial or failed writer.
    No acceptance decision is made from that observation alone. -/
def Drains (s : Writer) (n : Nat) (sched : Schedule) (r : WorkerRead.Record) : Prop :=
  ∃ parts sleep, channel .response (visible s n) sched = .ok parts ∧
    r = WorkerRead.capture sleep sched parts

theorem drained {s n sched r} (ok : Drains s n sched r) :
    r.snapshot.reason = .eof ∧ r.snapshot.buf = visible s n := by
  obtain ⟨ps,sleep,ch,rfl⟩ := ok
  have h := WorkerRead.observed ch sleep .linux {}
  exact ⟨h.1,h.2.1⟩

theorem response_iff {b es n sched r} (ok : Drains (send b es) n sched r)
    (os f k bytes) :
    (parent os f k (send b es) r).outcome = .received bytes ↔
      k = .main ∧ (send b es).phase = .flushed ∧
      Reaped os (observe f k (send b es)).wait ∧ bytes = b := by
  obtain ⟨eof,buf⟩ := drained ok
  constructor
  · intro got
    have reaped := ((WorkerRead.closed_iff ..).mp got).2.2.2.2
    obtain ⟨kind,done⟩ := (zero_iff ..).mp (required_exit reaped)
    have data := (WorkerRead.exact_count got).1
    rw [data] at buf
    simp only [visible,done,if_true,(exact_run b es).2 done] at buf
    exact ⟨kind,done,reaped,buf⟩
  · rintro ⟨_,done,reaped,eq⟩
    subst bytes
    have same : r.snapshot.buf = b := by
      rw [buf,visible,if_pos done,(exact_run ..).2 done]
    simp only [parent,WorkerRead.plain,eof,same]
    exact (complete_exit ..).mpr ⟨reaped,rfl⟩

/-- A faithful success of the earlier process pair has a writer and
    control history matching every finite prefix of the FIFO schedule.
    Read and write call boundaries may differ. -/
def Sent (p : Program) (u : Path) (frame wire : Bytes) : Prop :=
  let es := u.response.actions.flatMap extract
  WorkerRead.Traced p u frame wire ∧
  send wire es = ⟨[],wire,.flushed⟩ ∧
  (∃ a c, es = a ++ .flush true :: c ∧ send wire a = ⟨[],wire,.sending⟩) ∧
  (∀ xs, xs <+: u.response.actions →
    ∃ q, play .response {source := wire} xs = .ok q ∧
      send wire (xs.flatMap extract) = emitted q ∧
      buffer q <+: (emitted q).accepted ∧ (emitted q).accepted <+: wire) ∧
  ∃ parts, channel .response wire u.response = .ok parts ∧
    ∀ sleep, let record := WorkerRead.capture sleep u.response parts
      parent p.os u.flight .main (send wire es) record = confirmed p.os u.flight wire

theorem sent_iff (p u frame wire) :
    Sent p u frame wire ↔ FinishedProcess p u frame wire := by
  refine ⟨fun h => h.1.1,fun done => ?_⟩
  have ok := (WorkerRead.traced_iff ..).mpr done
  obtain ⟨_,ps,_,eq,ch,reported⟩ := ok.2
  rw [eq] at ch
  have exactWire := closed ch
  have good : (send wire (u.response.actions.flatMap extract)).phase = .flushed := by
    rw [exactWire]
  refine ⟨ok,exactWire,(WorkerSend.success_iff ..).mp good,
    fun _ pre => during ch pre,ps,ch,fun sleep => ?_⟩
  unfold parent
  rw [unchanged (required_exit done.1) good]
  exact (reported sleep).2.2.2.2.2.2.2

end WorkerSend
