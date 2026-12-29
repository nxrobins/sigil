import SourceCore.Witnesses
import SourceCore.Result

namespace SourceCore
open Functional TypedCore.Loop

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

/-- Each concrete record carries all six lowering sections. The kernel
    compares their bytes with the reference images by reduction. -/
private theorem lower {s : Wasm.Subject} {r : Record}
    (a0 : r.a0 = encode (Wasm.source s))
    (a1 : r.a1 = r.a0)
    (a2 : r.a2 = Lowering.imageBytes (Lowering.lower (Wasm.source s)))
    (choice : r.selection = Wasm.entry)
    (inner : r.inner = Wasm.binary (Wasm.body s))
    (outer : r.outer = []) :
    Wasm.check s (image r).a0 (image r).a1 (image r).a2 (image r).selection
      (image r).inner (image r).outer = true := by
  simp only [image,a1,a0,a2,choice,inner,outer]
  apply Wasm.accepts
  apply Lowering.validates_reference
  cases s with
  | echo => exact Pilot.echo_decodes
  | line l => exact Pilot.line_decodes l

theorem source_echo : check .echo record_echo = true := by
  have syntaxOK : TypedCore.check section_echo_4 section_echo_5 section_echo_6.toByteArray =
      some (TypedCore.echoTerm,Pilot.echo) := by decide +kernel
  simp only [check,matchesImage,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨rfl,rfl⟩,by decide +kernel⟩,syntaxOK,
    lower (r := record_echo) (s := .echo) rfl rfl rfl rfl rfl rfl⟩

theorem bound_echo : sameRecord .echo bundle_echo record_echo = true := by
  simp only [sameRecord,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨by decide +kernel,frame_echo⟩,source_echo⟩

theorem source_line : check (.line .normal) record_line = true := by
  have syntaxOK : read section_line_4 = some (tool .normal) ∧
      section_line_5 = section_line_4 := by decide +kernel
  simp only [check,matchesImage,accepts,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨rfl,rfl⟩,by decide +kernel⟩,syntaxOK,
    lower (r := record_line) (s := (.line .normal)) rfl rfl rfl rfl rfl rfl⟩

theorem bound_line : sameRecord (.line .normal) bundle_line record_line = true := by
  simp only [sameRecord,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨by decide +kernel,frame_line⟩,source_line⟩

theorem source_advance : check (.line .early) record_advance = true := by
  have syntaxOK : read section_advance_4 = some (tool .early) ∧
      section_advance_5 = section_advance_4 := by decide +kernel
  simp only [check,matchesImage,accepts,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨rfl,rfl⟩,by decide +kernel⟩,syntaxOK,
    lower (r := record_advance) (s := (.line .early)) rfl rfl rfl rfl rfl rfl⟩

theorem bound_advance : sameRecord (.line .early) bundle_advance record_advance = true := by
  simp only [sameRecord,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨by decide +kernel,frame_advance⟩,source_advance⟩

theorem result_echo (xs : Array UInt8) (b : Nat) (bytes : Array UInt8) (charge : Nat)
    (fits : xs.size ≤ 4096) :
    Result .echo record_echo.text xs b bytes charge ↔
      bytes = xs ∧ charge = 0 := by
  simpa [Wasm.need,Wasm.outputBytes] using
    exact_result (checked_record bound_echo).1 xs b bytes charge fits

theorem result_line (xs : Array UInt8) (b : Nat) (bytes : Array UInt8) (charge : Nat)
    (fits : xs.size ≤ 4096) :
    Result (.line .normal) record_line.text xs b bytes charge ↔
      Pilot.firstLF xs + 1 ≤ b ∧
      bytes = Pilot.firstLine xs ∧ charge = Pilot.firstLF xs + 1 :=
  exact_result (checked_record bound_line).1 xs b bytes charge fits

theorem result_advance (xs : Array UInt8) (b : Nat) (bytes : Array UInt8) (charge : Nat)
    (fits : xs.size ≤ 4096) :
    Result (.line .early) record_advance.text xs b bytes charge ↔
      Pilot.firstLF xs + 1 ≤ b ∧
      bytes = Pilot.firstLine xs ∧ charge = Pilot.firstLF xs + 1 :=
  exact_result (checked_record bound_advance).1 xs b bytes charge fits

end SourceCore
