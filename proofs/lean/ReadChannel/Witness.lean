import ReadChannel.Controls

namespace ReadChannel.Witness
open CsvRead ReadProvider
open ReadProvider.Witness (subject)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem canonical (d a xs es ys) :
    (∃ hist obs, assessClosed subject d a xs es = some (.guest (.ran hist obs (.ok ys)))) ↔
    sent es = xs ∧ (∃ q, accept subject d es = some q ∧ q.io.phase = .closed true) ∧
      fits d a xs ∧ xs.length < d.budget ∧ ys = header xs := ReadChannel.exact ys

theorem mismatch {s} (diff : s ≠ subject) (d a xs es) :
    assessClosed s d a xs es = none := by
  cases h : assessClosed s d a xs es with
  | none => rfl
  | some _ =>
    obtain ⟨_,_,yes⟩ := finished h
    rw [ReadProvider.Witness.change diff] at yes
    contradiction

theorem rejected {s} (bad : ReadStartup.accepts s = false) (d a xs es) :
    assessClosed s d a xs es = none := by
  have no := no_access (d:=d) (.inr (.inr (.inl bad))) es
  simp [assessClosed,no]

theorem wrong (d a xs es) :
    assessClosed {subject with previous := {subject.previous with reader :=
      {subject.previous.reader with guest := CsvRead.Evidence.altered}}} d a xs es = none :=
  rejected ReadStartup.Evidence.wrong d a xs es

theorem example_run :
    let d := Controls.context "a/b" [[[97]]] 7
    ∃ hist obs, assessClosed subject d Controls.arena [97,44,98,10,120,10]
      (schedule Controls.pair [Controls.change] Example.parts true) =
        some (.guest (.ran hist obs (.ok [97,44,98]))) := by
  let d := Controls.context "a/b" [[[97]]] 7
  have ok : precheck subject d = some ⟨7,[(0,[97]),(1,[98])]⟩ :=
    opened.mpr ⟨ReadProvider.Witness.accepted,by decide +kernel,by decide +kernel⟩
  have room : fits d Controls.arena (IO.bytes Example.parts) := by
    unfold fits
    decide +kernel
  obtain ⟨hist,out⟩ := required ok Example.good room (by decide +kernel) [Controls.change]
  exact ⟨hist,_,out⟩

end ReadChannel.Witness
