import HostEffects.Check

namespace HostEffects

theorem reencode {x : ByteArray} {xs : Bytes} (h : x.data.toList = xs) :
    x = xs.toByteArray := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [List.toList_data_toByteArray,h]

open Functional in
theorem exact_line {i : StreamLine.Image} (h : StreamLine.checked i = true) :
    i = StreamLine.reference i.layout := by
  obtain ⟨lo,entry,outer,_,inner,_⟩ := Wasm.checked h
  obtain ⟨dec,a1,_,a2⟩ := Lowering.validated lo
  have a0 := reencode (decoder_sound dec).2.symm
  have empty : i.outer = ByteArray.empty := by
    have z : i.outer.data.toList = [] := List.eq_nil_of_length_eq_zero (by
      simpa using (show i.outer.data.size = 0 from outer))
    exact reencode z
  have args := reencode entry
  have image := reencode inner.symm
  have lowered := reencode a2
  cases i
  simp only [StreamLine.reference,Wasm.source] at *
  congr
  exact a1.trans a0

theorem unique {b c} (p : Valid b) (q : Valid c) : b = c := by
  have profilesEq := p.declared.trans q.declared.symm
  have csv := (CsvRead.only_original.mp p.csv).trans (CsvRead.only_original.mp q.csv).symm
  have lines : b.line = c.line := by
    funext l
    exact (exact_line (p.line l).2).trans ((congrArg StreamLine.reference
      ((p.line l).1.trans (q.line l).1.symm)).trans (exact_line (q.line l).2).symm)
  have write := (of_decide_eq_true p.write).trans (of_decide_eq_true q.write).symm
  have store := (of_decide_eq_true p.store).trans (of_decide_eq_true q.store).symm
  have sources := (of_decide_eq_true p.sources).trans (of_decide_eq_true q.sources).symm
  have http := (of_decide_eq_true p.http).trans (of_decide_eq_true q.http).symm
  cases b
  cases c
  congr

/-- Read-ahead remains binding even when changing it preserves the output. -/
theorem incompatible {b l engine p xs es ys}
    (bad : ¬ (StreamLine.view es).received <+: xs) :
    verify b l engine p xs es ys = false :=
  Bool.eq_false_iff.mpr fun h => bad (verified.mp h).2.source.part

theorem no_extension {b l engine p xs es ys extra}
    (ok : verify b l engine p xs es ys = true) (miss : 10 ∉ ys) (nonempty : extra ≠ []) :
    verify b l engine p (xs ++ extra) es ys = false := by
  apply Bool.eq_false_iff.mpr
  intro second
  have eq := ((verified.mp ok).2.evidence miss).1.symm.trans
    ((verified.mp second).2.evidence miss).1
  exact nonempty (by simpa using eq.symm)

end HostEffects
