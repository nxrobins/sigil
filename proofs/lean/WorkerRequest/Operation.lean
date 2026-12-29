import WorkerRequest.Policy

namespace WorkerRequest
open Functional.Wasm hiding Bytes Request header
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply Deployment Catalogue

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

inductive Op where
  | install
  | call (budget : Nat) (input : Bytes)
deriving DecidableEq

def code : Op → UInt8
  | .install => 0
  | .call _ _ => 1

def suffix : Op → Bytes
  | .install => []
  | .call budget input => be 8 budget ++ field input []

def Terms (p : Policy) : Op → Prop
  | .install => True
  | .call budget input =>
    input.length ≤ p.limit ∧ sufficient p.required input.length ≤ budget ∧ budget ≤ p.ceiling

def operation (p : Policy) (op : UInt8) (xs : Bytes) : Option Op := do
  if op = 0 then
    if xs.isEmpty then some .install else none
  else if op = 1 then
    let (budget,body) ← word 8 xs
    let (input,rest) ← bounded 4096 body
    if rest.isEmpty ∧ input.length ≤ p.limit ∧ budget ≤ p.ceiling ∧
        sufficient p.required input.length ≤ budget then some (.call budget input)
    else none
  else none

theorem operation_iff {p : Policy} (hp : p.Valid) (op : UInt8) (xs : Bytes) (x : Op) :
    operation p op xs = some x ↔ Terms p x ∧ code x = op ∧ xs = suffix x := by
  unfold operation
  constructor
  · intro h
    split at h
    · rename_i eq
      split at h
      · rename_i empty
        cases h
        exact ⟨trivial,eq.symm,List.isEmpty_iff.mp empty⟩
      · contradiction
    · split at h
      · rename_i eq
        obtain ⟨budget,tail,bytes,h⟩ := (following ..).mp h
        obtain ⟨input,rest,body,h⟩ := (following ..).mp h
        simp only at h
        split at h
        · rename_i good
          cases h
          have last := (bounded_iff 4096 (by decide) ..).mp body
          refine ⟨⟨good.2.1,good.2.2.2,good.2.2.1⟩,eq.symm,?_⟩
          rw [((word_iff ..).mp bytes).2,last.2,List.isEmpty_iff.mp good.1]
          rfl
        · contradiction
      · contradiction
  · rintro ⟨ok,rfl,rfl⟩
    cases x with
    | install => rfl
    | call b input =>
      obtain ⟨small,funded,high⟩ := ok
      have w := (word_iff 8 b (suffix (.call b input)) (field input [])).mpr
        ⟨Nat.lt_of_le_of_lt high hp.2.2.2.2,rfl⟩
      have f := (bounded_iff 4096 (by decide) (field input []) input []).mpr
        ⟨Nat.le_trans small hp.2.2.1,rfl⟩
      simp [code,w,f,small,funded,high]

/-- Packet fields are the raw received bytes. Individual UTF-8 checks
    validate the name and source without replacing or normalizing them. -/
structure Packet where
  random : Digest
  frozen : Frozen
  record : Bytes
  cert : Bytes
  op : Op

def wire (x : Packet) : Bytes :=
  version ++ Approval.put x.random (code x.op :: (x.frozen.original.companion ++
    field x.frozen.name (field x.frozen.text (field x.record (field x.cert (suffix x.op))))))

def SubjectOK (name source record cert : Bytes) : Prop :=
  ByteArray.validateUTF8 name.toByteArray = true ∧ 0 ∉ name ∧ name ≠ [] ∧
  ByteArray.validateUTF8 source.toByteArray = true ∧ record ≠ [] ∧ cert ≠ []

def Good (x : Packet) : Prop :=
  x.frozen.Valid ∧ x.frozen.name.length ≤ 1024 ∧ x.frozen.text.length ≤ 65536 ∧
  x.record.length ≤ 4194304 ∧ x.cert.length ≤ 65536 ∧
  SubjectOK x.frozen.name x.frozen.text x.record x.cert ∧ Terms x.frozen.policy x.op
theorem wire_bound {x : Packet} (ok : Good x) : (wire x).length ≤ 4330754 := by
  have size := companion_length ok.1
  have terms := ok.2.2.2.2.2.2
  have suffixBound : (suffix x.op).length ≤ 4108 := by
    cases op : x.op with
    | install => exact Nat.zero_le _
    | call budget input =>
      rw [op] at terms
      have cap := Nat.le_trans terms.1 ok.1.1.2.2.1
      simp [suffix,field,be_length]
      omega
  simp only [wire,Approval.put_length,List.length_append,List.length_cons,field,be_length,
    show version.length = 8 from rfl]
  unfold Good at ok
  omega

end WorkerRequest
