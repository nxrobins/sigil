import WorkerRead.Progress

namespace WorkerRead
open Functional.Wasm hiding Bytes Request header invoke
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue WorkerStream WorkerProcess

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem bytes_append (xs ys : List Read) :
    bytesOf (xs++ys) = bytesOf xs ++ bytesOf ys := by
  simp [bytesOf,collect]

theorem bytes_cons (r : Read) (rs : List Read) :
    bytesOf (r::rs) = r.attempt.bytes ++ bytesOf rs := by
  simp [bytesOf,collect]

def Valid (s : Snapshot) (xs : List Read) : Prop :=
  s.reason = .waiting ∧ ahead xs ∧ (s.buf ++ bytesOf xs).length ≤ 4148

theorem running {s : Snapshot} (base : Safe s) (xs : List Read) :
    (scan s xs).reason = .waiting ↔ Valid s xs := by
  induction xs generalizing s with
  | nil =>
    simp only [scan,Valid]
    constructor
    · intro eq
      simpa [ahead,bytesOf,collect,eq] using (show s.buf.length ≤ 4148 by simpa [Safe,eq] using base)
    · exact And.left
  | cons r rs ih =>
    rw [scan,ih (safe_step base r)]
    simp only [Valid,bytes_cons,ahead,List.forall_mem_cons,List.length_append]
    simp only [step]
    split_ifs <;> simp_all <;> omega

theorem accumulated (s : Snapshot) (xs : List Read) (ok : Valid s xs) :
    scan s xs = ⟨s.buf ++ bytesOf xs,tally s.counts xs,.waiting⟩ := by
  induction xs generalizing s with
  | nil => simp [scan,tally,bytesOf,collect,← ok.1]
  | cons r rs ih =>
    obtain ⟨waiting,ontime,len⟩ := ok
    rw [bytes_cons,List.length_append,List.length_append] at len
    have early := ontime r (by simp)
    have small : ¬(s.buf ++ r.attempt.bytes).length > 4148 := by
      simp only [List.length_append]; omega
    have stepOK : step s r = ⟨s.buf ++ r.attempt.bytes,tick s.counts r.part,.waiting⟩ := by
      simp only [step,waiting,ne_eq,not_true_eq_false,if_false,Nat.not_le.mpr early,small]
    rw [scan,stepOK,ih _ ⟨rfl,fun x h => ontime x (List.mem_cons_of_mem _ h),by
      simp only [List.length_append]; omega⟩,bytes_cons,List.append_assoc]
    rfl

def Passing (xs : List Read) : Prop := ahead xs ∧ (bytesOf xs).length ≤ 4148

theorem reading (xs : List Read) :
    (scan {} xs).reason = .waiting ↔ Passing xs := by
  rw [running (by simp [Safe])]
  simp [Valid,Passing]

theorem passing_prefix {xs ys : List Read} (ok : Passing xs) (p : ys <+: xs) :
    Passing ys ∧ bytesOf ys <+: bytesOf xs := by
  obtain ⟨rest,rfl⟩ := p
  have a := ok.2
  rw [bytes_append,List.length_append] at a
  exact ⟨⟨fun x h => ok.1 x (by simp [h]),by omega⟩,⟨bytesOf rest, (bytes_append ..).symm⟩⟩

theorem progress {xs : List Read} (ok : Passing xs) :
    scan {} xs = ⟨bytesOf xs,tally {} xs,.waiting⟩ :=
  accumulated {} xs ⟨rfl,ok⟩

theorem has_bytes (r : Record) (wire : Bytes) :
    r.snapshot.reason = .eof ∧ r.snapshot.buf = wire ↔
      Passing r.reads ∧ r.lastCheck < wall ∧ r.eof = true ∧ wire = bytesOf r.reads := by
  by_cases ok : Passing r.reads
  · cases last : r.eof <;> by_cases late : wall ≤ r.lastCheck <;>
      simp [Record.snapshot,progress ok,stop,last,ok,late,eq_comm] <;> omega
  · have failed := mt (reading r.reads).mp ok
    have neq : (scan {} r.reads).reason ≠ .eof := by
      suffices ∀ xs (s : Snapshot), s.reason ≠ .eof → (scan s xs).reason ≠ .eof from
        this _ _ (by decide)
      intro xs
      induction xs with
      | nil => exact fun _ h => h
      | cons a rest ih =>
        intro s h
        apply ih
        simp only [step]
        split_ifs <;> simp [h]
    simp [Record.snapshot,stop,failed,neq,ok]

/-- Any finite prefix, including a full valid frame, can still be followed
    by a deadline. There is no implied EOF or liveness from a byte count. -/
theorem no_close {xs : List Read} (ok : Passing xs) (late : wall ≤ t) (flag : Bool) :
    (Record.mk xs t flag).snapshot = ⟨bytesOf xs,tally {} xs,.timeout⟩ := by
  simp [Record.snapshot,stop,progress ok,late]

theorem retry_only (r : Read) (h : r.attempt.bytes = []) :
    r.part = .blocked ∨ r.part = .interrupted := by
  rcases r with ⟨t,_|_|⟨x,xs⟩⟩ <;> simp_all [Read.attempt]

end WorkerRead
