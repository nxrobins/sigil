import Functional.Pilot.Line

namespace Functional.Pilot

/-- Closed proof selection. A novel program requires a new proof. -/
def verifiedLine (p : Program) : Bool :=
  decide (p = lineCode .normal ∨ p = lineCode .early)

def checkLine (raw : ByteArray) : Bool :=
  match decode raw with
  | some p => verifiedLine p
  | none => false

def LineContract (p : Program) : Prop :=
  ∀ xs : Array UInt8, xs.size ≤ 4096 →
    ∀ budget bound : Nat, 20 * (xs.size + 1) ≤ bound → Meets p xs budget bound

theorem verifiedLine_sound {p : Program} (h : verifiedLine p = true) : LineContract p := by
  simp only [verifiedLine, decide_eq_true_eq] at h
  rcases h with rfl | rfl
  · exact line_correct .normal
  · exact line_correct .early

theorem checkLine_sound {raw : ByteArray} (h : checkLine raw = true) :
    ∃ p, decode raw = some p ∧ encode p = raw.data.toList ∧ p.wf = true ∧ LineContract p := by
  unfold checkLine at h
  cases hd : decode raw with
  | none => simp [hd] at h
  | some p =>
    rw [hd] at h
    exact ⟨p, rfl, (decoder_sound hd).2, (decoder_sound hd).1, verifiedLine_sound h⟩

set_option maxHeartbeats 2000000 in
theorem line_decodes (l : Layout) :
    decode (encode (lineCode l)).toByteArray = some (lineCode l) := by
  apply decode_encoding _ (line_wf l)
  all_goals cases l <;> decide +kernel

theorem line_accepts (l : Layout) : checkLine (encode (lineCode l)).toByteArray = true := by
  rw [checkLine, line_decodes]
  cases l <;> simp [verifiedLine]

end Functional.Pilot
