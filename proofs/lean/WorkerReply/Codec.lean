import Functional.Wasm.Admission

namespace WorkerReply
open Functional.Wasm hiding Bytes
open Functional.Wasm.Admission Functional.Wasm.Review

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-- The parent supplies the actual digest of its immutable sent frame.
    No inference from equal digests to equal requests is used. -/
abbrev Digest := { bs : Bytes // bs.length = 32 }
abbrev HashFrame := Bytes → Digest

def version : Bytes := [83,73,71,73,76,45,87,1]

def prefixBytes (tag : Digest) : Bytes := version ++ tag.val

theorem prefix_size (tag : Digest) : (prefixBytes tag).length = 40 := by
  simp [prefixBytes,version,tag.property]

theorem exact_word (xs : Bytes) :
    readBE xs < 256 ^ xs.length ∧ be xs.length (readBE xs) = xs := by
  rw [← List.reverse_reverse xs]
  generalize xs.reverse = rev
  induction rev with
  | nil => exact ⟨by decide,rfl⟩
  | cons b xs ih =>
    rw [List.reverse_cons]
    generalize xs.reverse = ys at *
    have h : readBE (ys ++ [b]) = readBE ys * 256 + b.toNat := by
      simp [readBE]
    have lb := b.toNat_lt
    rw [h,List.length_append,List.length_singleton,Nat.pow_succ,be]
    have div : (readBE ys * 256 + b.toNat) / 256 = readBE ys := by omega
    have r : (readBE ys * 256 + b.toNat) % 256 = b.toNat := by omega
    rw [div,r,ih.2,UInt8.ofNat_toNat]
    exact ⟨by omega,rfl⟩

def word (k : Nat) (xs : Bytes) : Option (Nat × Bytes) :=
  if k ≤ xs.length then some (readBE (xs.take k), xs.drop k) else none

theorem word_iff (k n : Nat) (xs rest : Bytes) :
    word k xs = some (n,rest) ↔ n < 256 ^ k ∧ xs = be k n ++ rest := by
  constructor
  · unfold word
    split
    · rename_i le
      intro eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
      have h := exact_word (xs.take k)
      rw [List.length_take, Nat.min_eq_left le] at h
      exact ⟨h.1, by rw [h.2,List.take_append_drop]⟩
    · simp
  · rintro ⟨le,rfl⟩
    have l := be_length k n
    have t : (be k n ++ rest).take k = be k n := by
      simpa only [l] using List.take_left (l₁ := be k n) (l₂ := rest)
    have d : (be k n ++ rest).drop k = rest := by
      simpa only [l] using List.drop_left (l₁ := be k n) (l₂ := rest)
    simp [word,t,d,be_roundtrip k n le,l]

/-- Installation requires just the header. For calls the last length
    must account for the entire remaining buffer, including at size zero. -/
def payload (xs : Bytes) : Option Reply := do
  let (charge,tail) ← word 8 xs
  let (n,body) ← word 4 tail
  if n ≤ 4096 ∧ body.length = n then some ⟨body.toArray,charge⟩ else none

def valid (a : Reply) : Prop := a.charge < 256^8 ∧ a.bytes.size ≤ 4096

def encode (a : Reply) : Bytes :=
  be 8 a.charge ++ (be 4 a.bytes.size ++ a.bytes.toList)

theorem payload_iff (xs : Bytes) (a : Reply) :
    payload xs = some a ↔ valid a ∧ xs = encode a := by
  constructor
  · unfold payload
    cases h : word 8 xs with
    | none => simp
    | some w =>
      rcases w with ⟨charge,tail⟩
      obtain ⟨range,eq⟩ := (word_iff ..).mp h
      simp only [Option.bind_eq_bind,Option.bind]
      cases k : word 4 tail with
      | none => simp
      | some y =>
        rcases y with ⟨n,body⟩
        obtain ⟨_,rfl⟩ := (word_iff ..).mp k
        simp only
        split
        · rename_i size
          intro hv
          cases hv
          simp [valid,encode,eq,range,size.2,size.1]
        · simp
  · rintro ⟨⟨charge,size⟩,rfl⟩
    have lim : a.bytes.size < 256^4 := by omega
    have h := (word_iff 8 a.charge (encode a) (be 4 a.bytes.size ++ a.bytes.toList)).mpr
      ⟨charge,rfl⟩
    have k := (word_iff 4 a.bytes.size (be 4 a.bytes.size ++ a.bytes.toList) a.bytes.toList).mpr
      ⟨lim,rfl⟩
    simp [payload,h,k,size]

def strip (tag : Digest) (wire : Bytes) : Option Bytes :=
  if wire.take 40 = prefixBytes tag then some (wire.drop 40) else none

theorem strip_iff (tag : Digest) (wire rest : Bytes) :
    strip tag wire = some rest ↔ wire = prefixBytes tag ++ rest := by
  constructor
  · unfold strip
    split
    · rename_i h
      intro eq
      rw [← Option.some.inj eq, ← h,List.take_append_drop]
    · simp
  · rintro rfl
    have l := prefix_size tag
    unfold strip
    rw [← l, List.take_left,List.drop_left,if_pos rfl]

def decode (tag : Digest) (wire : Bytes) : Option Reply :=
  (strip tag wire).bind payload

def installed (tag : Digest) (wire : Bytes) : Prop := strip tag wire = some []

def reply (tag : Digest) (a : Reply) : Bytes := prefixBytes tag ++ encode a

theorem decode_iff (tag : Digest) (wire : Bytes) (a : Reply) :
    decode tag wire = some a ↔ valid a ∧ wire = reply tag a := by
  simp only [decode,Option.bind_eq_some_iff,strip_iff,payload_iff,reply]
  grind

theorem install_iff (tag : Digest) (wire : Bytes) :
    installed tag wire ↔ wire = prefixBytes tag := by
  simp [installed,strip_iff]

theorem reply_length (tag : Digest) (a : Reply) :
    (reply tag a).length = 52 + a.bytes.size := by
  simp only [reply,encode,List.length_append,prefix_size,be_length,Array.length_toList]
  omega

theorem distinct (tag other : Digest) (wire : Bytes) (a : Reply)
    (ok : decode tag wire = some a) : ¬installed other wire ∧ wire.length ≤ 4148 := by
  obtain ⟨⟨_,bound⟩,rfl⟩ := (decode_iff ..).mp ok
  rw [install_iff,reply_length]
  refine ⟨fun h => ?_,by omega⟩
  have l := congrArg List.length h
  rw [reply_length,prefix_size] at l
  omega

theorem digest_exact (tag other : Digest) (wire : Bytes) (a b : Reply)
    (l : decode tag wire = some a) (r : decode other wire = some b) :
    tag = other ∧ a = b := by
  have h := (strip_iff tag wire (encode a)).mpr ((decode_iff ..).mp l).2
  have k := (strip_iff other wire (encode b)).mpr ((decode_iff ..).mp r).2
  unfold strip at h k
  split at h <;> try contradiction
  split at k <;> try contradiction
  rename_i ht ho
  have tags : tag = other := Subtype.ext (List.append_cancel_left (ht.symm.trans ho))
  subst other
  exact ⟨rfl,Option.some.inj (l.symm.trans r)⟩

end WorkerReply
