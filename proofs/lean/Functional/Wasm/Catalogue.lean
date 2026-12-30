import Functional.Wasm.Init

namespace Functional.Wasm.Catalogue

/-- The operator chooses the contract. Implementations of the line
    contract need no ordering and the program cannot select a contract. -/
inductive Contract where
  | echo | firstLine
deriving DecidableEq

def contract : Subject → Contract
  | .echo => .echo
  | .line _ => .firstLine

def cost : Contract → Array UInt8 → Nat
  | .echo, _ => 0
  | .firstLine, xs => Pilot.cost xs

def output : Contract → Array UInt8 → Array UInt8
  | .echo, xs => xs
  | .firstLine, xs => Pilot.firstLine xs

structure Sections where
  a0 : ByteArray
  a1 : ByteArray
  a2 : ByteArray
  selection : ByteArray
  inner : ByteArray
  outer : ByteArray

/-- These are the exact comparisons made by the restricted launcher.
    The shared entry section also contains the complete declaration prefix. -/
def row (s : Subject) (w : Sections) : Bool :=
  w.a0.data.toList == encode (source s) &&
  w.a1.data == w.a0.data &&
  w.a2.data.toList == Lowering.imageBytes (Lowering.lower (source s)) &&
  w.selection.data.toList == entry &&
  w.inner.data.toList == binary (body s) && w.outer.size == 0

def matchesContract (c : Contract) (w : Sections) : Bool :=
  match c with
  | .echo => row .echo w
  | .firstLine => row (.line .normal) w || row (.line .early) w

theorem row_iff (s : Subject) (w : Sections) :
    row s w = true ↔ check s w.a0 w.a1 w.a2 w.selection w.inner w.outer = true := by
  simp only [row,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩,hf⟩
    have dec : decode (encode (source s)).toByteArray = some (source s) := by
      cases s with
      | echo => exact Pilot.echo_decodes
      | line l => exact Pilot.line_decodes l
    have hh : w.a0 = (encode (source s)).toByteArray := by
      apply ByteArray.ext
      simp [← ha]
    simp [check,Lowering.validate,ByteArray.ext hb,hh,dec,hc,hd,he,hf,parse,parses,guard,well_typed]
  · intro h
    obtain ⟨hl,hd,hf,_,he,_⟩ := checked h
    obtain ⟨ha,hb,_,hc⟩ := Lowering.validated hl
    exact ⟨⟨⟨⟨⟨(decoder_sound ha).2.symm,congrArg ByteArray.data hb⟩,hc⟩,hd⟩,he.symm⟩,hf⟩

theorem selection_iff (c : Contract) (w : Sections) :
    matchesContract c w = true ↔
    ∃ s, contract s = c ∧ check s w.a0 w.a1 w.a2 w.selection w.inner w.outer = true := by
  cases c <;> simp only [matchesContract,Bool.or_eq_true,row_iff] <;> constructor
  · intro h
    exact ⟨.echo,rfl,h⟩
  · rintro ⟨s,he,h⟩
    cases s <;> first | exact h | contradiction
  · rintro (h | h)
    · exact ⟨.line .normal,rfl,h⟩
    · exact ⟨.line .early,rfl,h⟩
  · rintro ⟨s,he,h⟩
    cases s with
    | echo => contradiction
    | line l => cases l <;> first | exact .inl h | exact .inr h

theorem of_checked (c : Contract) {s : Subject} {a0 a1 a2 selection inner outer : ByteArray}
    (h : check s a0 a1 a2 selection inner outer = true) (hc : contract s = c) :
    matchesContract c ⟨a0,a1,a2,selection,inner,outer⟩ = true :=
  (selection_iff _ _).mpr ⟨s,hc,h⟩

theorem sound {c : Contract} {w : Sections} (h : matchesContract c w = true)
    (xs : Array UInt8) (hx : xs.size ≤ 4096) (b : Nat) (hb : b < 2^64) :
    ∃ s, contract s = c ∧
      Spec.Corresponds s w.a0 w.a1 w.a2 w.selection w.inner w.outer xs b ∧
      let r := expected s xs b
      if cost c xs ≤ b then
        ∃ v, r.pc = .halt (.returned v) ∧ unpackResult xs v = some (output c xs) ∧
          r.fuel + cost c xs = b
      else r.pc = .halt .exhausted ∧ r.fuel = 0 ∧ r.trace = Pilot.paid xs b := by
  obtain ⟨s,rfl,hs⟩ := (selection_iff c w).mp h
  have hc := Spec.checked_semantics hs xs hx b hb
  refine ⟨s,rfl,hc,?_⟩
  cases s <;> exact hc.output

end Functional.Wasm.Catalogue
