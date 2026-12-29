import SourceCore.Derivation
import SourceCore.Record

namespace SourceCore
open TypedCore.Loop
open Functional.Wasm (Subject)
open Functional

/-- Reverse the short arithmetic embedding. Long parameter names must
    be encoded at every use, including uses under multiplication. -/
def scalar : Expr → Option TypedCore.Term
  | .ptr => some .ptr
  | .len => some .len
  | .lit n => some (.lit n)
  | .times a b => do return .mul (← scalar a) (← scalar b)
  | .plus a b => do return .add (← scalar a) (← scalar b)
  | _ => none

theorem scalar_roundtrip (t : TypedCore.Term) :
    scalar (expression t) = some t := by
  induction t <;> simp_all [scalar,expression]

def encoded : UnitBody → Option Bytes
  | ⟨.echo,.ret e⟩ => do return TypedCore.header ++ (← scalar e).encode
  | ⟨.scan,b⟩ => some (wire b)
  | _ => none

theorem encoding (s : Subject) : encoded (unitFor s) = some (spelling s) := by
  cases s with
  | echo => simp [encoded,unitFor,program,signature,scalar_roundtrip,spelling]
  | line l => rfl

def image (r : Record) : Image :=
  ⟨r.typed,r.desugared,r.a0.toByteArray,r.a1.toByteArray,r.a2.toByteArray,
    r.selection.toByteArray,r.inner.toByteArray,r.outer.toByteArray⟩

/-- Advisory check on decoded sections. Only the leading effect byte
    of section 10 belongs to this check. Use sameRecord to compare the
    entire capture. No verification of opaque security data is inferred. -/
def check (s : Subject) (r : Record) : Bool :=
  decide (r.name = ascii "pilot.sigil") &&
  decide (r.info.head? = some (signature s).marker) &&
  acceptsText s r.text && matchesImage s (image r)

/-- The original, bounded record is supplied separately.
    Even an edit to whitespace invalidates a match on this record. -/
def sameRecord (s : Subject) (held : Bytes) (r : Record) : Bool :=
  decide (held.length ≤ 4194304) && decide (r.encode = held) && check s r

/-- A retained record fixes every field, even when no semantic check
    on an edited field is part of the source grammar. -/
theorem pinned {held : Bytes} {r : Record} (fits : held.length ≤ 4194304)
    (exactBytes : r.encode = held)
    (s : Subject) (u : Record) :
    sameRecord s held u = true ↔ u = r ∧ check s u = true := by
  simp only [sameRecord,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨cap,eq⟩,ok⟩
    exact ⟨SourceCore.unique (by rwa [eq]) (eq.trans exactBytes.symm),ok⟩
  · rintro ⟨rfl,ok⟩
    exact ⟨⟨fits,exactBytes⟩,ok⟩

theorem identical {s held r t u} (a : sameRecord s held r = true)
    (b : sameRecord t held u = true) : r = u ∧ s = t := by
  simp only [sameRecord,check,Bool.and_eq_true,decide_eq_true_eq] at a b
  obtain ⟨⟨cap,one⟩,⟨⟨_,_⟩,x⟩,_⟩ := a
  obtain ⟨⟨_,two⟩,⟨⟨_,_⟩,y⟩,_⟩ := b
  obtain rfl := SourceCore.unique (x := r) (by rwa [one]) (one.trans two.symm)
  exact ⟨rfl,determined x y⟩

def runText (raw : Bytes) (xs : Array UInt8) (budget n : Nat) : Option Machine := do
  let unit ← elaborate raw
  return execute unit.body xs budget n

structure Checked (s : Subject) (r : Record) : Prop where
  name : r.name = ascii "pilot.sigil"
  marker : r.info.head? = some (signature s).marker
  grammar : Source r.text (unitFor s)
  parsed : elaborate r.text = some (unitFor s)
  typed : (elaborate r.text >>= encoded) = some r.typed ∧ r.desugared = r.typed
  lower : Secured s (image r)
  steps : ∀ xs b n, runText r.text xs b n = some (execute (program s) xs b n)
  finishes : ∀ xs : Array UInt8, xs.size ≤ 4096 → ∀ b n, ticks s xs ≤ n →
    (runText r.text xs b n >>= outcome) = some (Wasm.expected s xs b)

theorem checked {s r} (valid : check s r = true) : Checked s r := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at valid
  obtain ⟨⟨⟨name,marker⟩,src⟩,ok⟩ := valid
  have doc := (sound s _).mp src
  have actual := elaborated doc
  have original := secured ok
  have wire : r.typed = spelling s := original.exactBytes.1
  have steps : ∀ xs b n, runText r.text xs b n = some (execute (program s) xs b n) := by
    intro xs b n
    rw [runText,actual]
    rfl
  refine ⟨name,marker,doc,actual,⟨?_,original.exactBytes.2⟩,original,steps,?_⟩
  · rw [actual,wire]
    exact encoding s
  · intro xs hx b n hn
    rw [steps]
    exact terminal s xs hx b n hn

/-- Every concrete result below starts from a bounded, byte-for-byte
    witness. This fixes the subject and every field of the capture. -/
theorem checked_record {s held r} (valid : sameRecord s held r = true) :
    Checked s r ∧ r.encode = held ∧
      ∀ t u, sameRecord t held u = true → r = u ∧ s = t := by
  obtain ⟨⟨cap,eq⟩,ok⟩ := (show
      (held.length ≤ 4194304 ∧ r.encode = held) ∧ check s r = true from by
    simpa only [sameRecord,Bool.and_eq_true,decide_eq_true_eq] using valid)
  exact ⟨checked ok,eq,fun _ _ other => identical valid other⟩

open Wasm.Spec Wasm.Spec.Context Wasm.Security

/-- Source runs and the actual modeled calls, in both directions.
    Cooperative exhaustion remains an observable terminal outcome. -/
theorem invocation {s r} (src : Checked s r) (req xs b out meter) :
    candidate s r.sections req xs b = some (out,meter) ↔
      Wasm.select req r.inner.toByteArray = some (Wasm.body s) ∧
      xs.size ≤ 4096 ∧ b < 2^64 ∧
      (runText r.text xs b (ticks s xs) >>= outcome) = some out ∧
      meter = meterAt s xs b (Wasm.nWasm xs) := by
  rw [src.steps]
  exact src.lower.invocation ..

end SourceCore
