import ReadProvider.Prefix

namespace ReadProvider.IO
open CsvRead

/-- Each response in the progressing part may be shorter than requested.
    Retry means the same handle remains live without a payload. -/
inductive Progress where
  | retry (n : Nat)
  | chunk (n : Nat) (xs : Bytes)
  deriving Repr, DecidableEq

def Progress.good : Progress → Prop
  | .retry n => 0 < n ∧ n ≤ 9223372036854775807
  | .chunk n xs => xs ≠ [] ∧ xs.length ≤ n ∧ n ≤ 9223372036854775807

def Progress.bytes : Progress → Bytes
  | .retry _ => []
  | .chunk _ xs => xs

def Progress.events (h : Handle) : Progress → List Record
  | .retry n => [(h,.ask n),(h,.retry)]
  | .chunk n xs => [(h,.ask n),(h,.bytes xs)]

def schedule (h : Handle) (plan : List Progress) :=
  plan.flatMap (Progress.events h)

def bytes (plan : List Progress) := plan.flatMap Progress.bytes

def eof (h : Handle) : List Record := [(h,.ask 1),(h,.bytes []),(h,.release)]
def fail (h : Handle) : List Record := [(h,.ask 1),(h,.error),(h,.release)]

theorem move (h xs ys) {p : Progress} (valid : p.good) :
    run h ⟨.idle,xs,p.bytes ++ ys⟩ (Progress.events h p) =
      some ⟨.idle,xs ++ p.bytes,ys⟩ := by
  cases p with
  | retry n =>
    simp [Progress.good] at valid
    simp [run,Progress.events,Progress.bytes,step,advance,valid]
  | chunk n part =>
    cases part with
    | nil => simp [Progress.good] at valid
    | cons x tail =>
      simp [Progress.good] at valid
      have pos : 0 < n := by omega

      simp [run,Progress.events,Progress.bytes,step,advance,pos,valid]

theorem transfers (h xs ys) {plan : List Progress} (good : ∀ p ∈ plan, Progress.good p) :
    run h ⟨.idle,xs,bytes plan ++ ys⟩ (schedule h plan) =
      some ⟨.idle,xs ++ bytes plan,ys⟩ := by
  induction plan generalizing xs with
  | nil => simp [run,schedule,bytes]
  | cons p ps ih =>
    simp only [schedule,bytes,List.flatMap_cons,split_run]
    rw [List.append_assoc,move h _ _ (good p (by simp)),Option.bind_some]
    simpa [schedule,bytes] using ih (xs ++ p.bytes) (fun x mem => good x (by simp [mem]))

theorem complete (p h) {plan : List Progress} (good : ∀ x ∈ plan, Progress.good x) :
    replay p h (bytes plan) (schedule h plan ++ eof h) =
      some (.complete ⟨p,h.key⟩ (bytes plan)) := by
  have eq := transfers h [] [] good
  rw [List.append_nil,List.nil_append] at eq
  rw [replay,start,split_run,eq]
  simp [eof,run,step,advance,finish]

theorem interrupted (p h tail) {plan : List Progress} (good : ∀ x ∈ plan, Progress.good x) :
    replay p h (bytes plan ++ tail) (schedule h plan ++ fail h) =
      some (.interrupted ⟨p,h.key⟩ (bytes plan)) := by
  rw [replay,start,split_run,transfers h [] tail good]
  simp [fail,run,step,advance,finish]

theorem premature (p h) {plan : List Progress} (good : ∀ x ∈ plan, Progress.good x)
    {tail : Bytes} (more : tail ≠ []) :
    replay p h (bytes plan ++ tail) (schedule h plan ++ eof h) = none := by
  rw [replay,start,split_run,transfers h [] tail good]
  simp [eof,run,step,advance,more]

theorem unique_end {p h source es t} (done : replay p h source es = some t)
    {ys} (extra : ys ≠ []) : replay p h source (es ++ ys) = none := by
  obtain ⟨q,ran,last⟩ := Option.bind_eq_some_iff.mp done
  have final : ∃ b, q.phase = .closed b := by
    unfold finish at last
    split at last <;> first | exact ⟨_,by assumption⟩ | contradiction
  obtain ⟨b,stop⟩ := final
  rw [replay,split_run,ran,Option.bind_some]
  cases more : run h q ys with
  | none => rfl
  | some r => exact False.elim (extra (closed_last stop more).1)

end ReadProvider.IO
