import Fallible.Evidence

namespace Fallible

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem carrier_controls :
    valid .result .result (convention .result) = true ∧
    valid .optional .optional (convention .optional) = true ∧
    valid .result .optional (convention .result) = false ∧
    valid .optional .result (convention .optional) = false ∧
    valid .result .result emitted.layout = false ∧
    valid .result .result {shadow.layout with stop := 1} = false ∧
    valid .result .result {shadow.layout with no := 1} = false ∧
    valid .optional .optional {convention .optional with success := 1} = false := by
  decide +kernel

theorem specialization_controls :
    let generic : Template := ⟨[.bound,.bound],0⟩
    accepts generic .word ⟨[.word,.word],.word,0⟩ = true ∧
    accepts generic .word ⟨[.word,.word],.word,1⟩ = false ∧
    accepts generic .flag ⟨[.word,.word],.word,0⟩ = false ∧
    accepts {generic with index := 2} .word ⟨[.word,.word],.word,2⟩ = false ∧
    accepts polyId .flag ⟨[.flag],.flag,0⟩ = true := by decide +kernel

theorem changed_summary (o) :
    let s := dependencies o .aligned
    verifies o s.subject {s with digitRevision := 2} = false ∧
    verifies o s.subject {s with pairRevision := 2} = false ∧
    verifies o s.subject {s with specific := {wordId with localId := 1}} = false := by
  dsimp only
  simp [Bool.eq_false_iff,verified_iff,dependencies,wordId]

theorem no_cross_use (v w s) :
    verifies .toolFirst (image .libraryFirst v) s = false ∧
    verifies .libraryFirst (image .toolFirst w) s = false := by
  constructor
  · exact Bool.eq_false_iff.mpr fun ok => orders v _ (verified_iff.mp ok).1
  · exact Bool.eq_false_iff.mpr fun ok => orders _ w (verified_iff.mp ok).1.symm

theorem positive_control (o) :
    verifies o (image o .aligned) (dependencies o .aligned) = true :=
  verified_iff.mpr ⟨rfl,rfl⟩

theorem bad_witness (o) :
    verifies o (image o .actual) (dependencies o .aligned) = false :=
  fail_closed (by simp [recognizes])

theorem out_of_domain {xs : Input} (h : 4096 < xs.length) (o raw s) :
    denote o raw s xs = none := by simp [denote,h]

theorem examples :
    let val : Input := [53,50]
    let first : Input := [47,50]
    let second : Input := [53,58]
    requested val = [52] ∧ visible (predict .actual val) 7 37 = some [] ∧
    requested first = [] ∧ visible (predict .actual first) 7 37 = some [1] ∧
    requested second = [] ∧ visible (predict .actual second) 7 37 = some [2] ∧
    visible (predict .actual val) 6 37 = none ∧
    visible (predict .aligned val) 7 36 = none ∧
    visible (predict .actual val) 7 36 = some [] ∧
    visible (predict .aligned first) 3 12 = some [] ∧
    visible (predict .actual first) 3 12 = none ∧
    visible (predict .actual [53]) 0 0 = some [] := by decide +kernel

theorem retained :
    settle 3 11 (predict .actual [47,50]).trace =
      ⟨[.read 0 47,.read 1 50,.pay .pair,.pay .digit,.pay .record],some (.record 0 1)⟩ ∧
    settle 3 12 (predict .actual [47,50]).trace =
      ⟨[.read 0 47,.read 1 50,.pay .pair,.pay .digit,.pay .record,
        .record 0 1,.tag 0,.tag 0,.field 1],some (.emit 1)⟩ := by decide +kernel

end Fallible
