import WorkerRequest.Parser

namespace WorkerRequest
open Functional.Wasm hiding Bytes Request header
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply Deployment Catalogue

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-- The outer worker fields are big endian. Each captured section
    instead begins with a one-byte tag and a little-endian u32 length. -/
def readSection (tag : Nat) (xs : Bytes) : Option (Bytes × Bytes) := do
  let (t,tail) ← byte xs
  if t ≠ UInt8.ofNat tag then none else
  let (size,body) ← block 4 tail
  block (readBE size.reverse) body

theorem section_iff (tag : Nat) (xs data rest : Bytes) :
    readSection tag xs = some (data,rest) ↔ data.length < 256^4 ∧
      xs = UInt8.ofNat tag :: ((be 4 data.length).reverse ++ (data ++ rest)) := by
  unfold readSection
  constructor
  · intro h
    obtain ⟨t,tail,read,h⟩ := (following ..).mp h
    simp only at h
    split at h
    · contradiction
    · rename_i same
      obtain ⟨len,body,size,bodyRead⟩ := (following ..).mp h
      obtain ⟨l,rfl⟩ := (block_iff ..).mp size
      obtain ⟨bytes,rfl⟩ := (block_iff ..).mp bodyRead
      have code := exact_word len.reverse
      rw [List.length_reverse,l,← bytes] at code
      rw [(byte_iff ..).mp read,of_not_not same,code.2,List.reverse_reverse]
      exact ⟨code.1,rfl⟩
  · rintro ⟨le,rfl⟩
    apply (following ..).mpr
    refine ⟨UInt8.ofNat tag,_,(byte_iff ..).mpr rfl,?_⟩
    simp only [ne_eq,not_true_eq_false,if_false]
    apply (following ..).mpr
    refine ⟨(be 4 data.length).reverse,data ++ rest,
      (block_iff ..).mpr ⟨by simp [be_length],rfl⟩,?_⟩
    simp only [List.reverse_reverse,be_roundtrip _ _ le,block_iff,and_self]

def replayFields (tag : Nat) (xs : Bytes) : List Bytes → Bool
  | [] => xs.isEmpty
  | value :: fields =>
    match readSection tag xs with
    | none => false
    | some (data,rest) => data == value && replayFields (tag+1) rest fields

theorem fields_iff (tag : Nat) (xs : Bytes) (fields : List Bytes)
    (small : xs.length ≤ 4194304) :
    replayFields tag xs fields = true ↔ xs = Binding.frames tag fields := by
  induction fields generalizing tag xs with
  | nil => simp [replayFields,Binding.frames]
  | cons value fields ih =>
    constructor
    · rw [replayFields]
      cases h : readSection tag xs with
      | none => simp
      | some pair =>
        rcases pair with ⟨data,rest⟩
        obtain ⟨_,rfl⟩ := (section_iff ..).mp h
        simp only [List.length_cons,List.length_append] at small
        simp only [Bool.and_eq_true,beq_iff_eq,ih (tag+1) rest (by omega)]
        rintro ⟨rfl,rfl⟩
        rfl
    · rintro rfl
      simp only [Binding.frames,List.length_cons,List.length_append] at small
      have got := (section_iff tag (Binding.frames tag (value :: fields))
        value (Binding.frames (tag+1) fields)).mpr ⟨by omega,rfl⟩
      rw [replayFields,got]
      simp [ih (tag+1) (Binding.frames (tag+1) fields) (by omega)]

def replay (r : Binding.Record) (xs : Bytes) : Bool :=
  if xs.length > 4194304 then false else
  match consume [83,73,71,73,76,45,70,67,1] xs with
  | none => false
  | some tail => replayFields 1 tail r.fields

theorem replay_iff (r : Binding.Record) (xs : Bytes) :
    replay r xs = true ↔ xs.length ≤ 4194304 ∧ xs = r.encode := by
  unfold replay
  split
  · rename_i large
    simp [Nat.not_le.mpr large]
  · rename_i size
    constructor
    · cases h : consume _ xs with
      | none => simp
      | some tail =>
        have start := (consume_iff ..).mp h
        subst xs
        have limit : tail.length ≤ 4194304 := by simp at size; omega
        intro done
        refine ⟨Nat.le_of_not_gt size,?_⟩
        rw [(fields_iff _ _ _ limit).mp done]; rfl
    · rintro ⟨small,rfl⟩
      have got := (consume_iff _ r.encode (Binding.frames 1 r.fields)).mpr
        (show r.encode = [83,73,71,73,76,45,70,67,1] ++ Binding.frames 1 r.fields from rfl)
      rw [got]
      exact (fields_iff 1 _ r.fields (by simp [Binding.Record.encode] at small; omega)).mpr rfl
end WorkerRequest
