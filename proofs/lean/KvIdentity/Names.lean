import Std

namespace KvIdentity

abbrev Octets := List UInt8
/-- Opaque, separately supplied output of the runtime library. -/
abbrev Digest := { bytes : Octets // bytes.length = 32 }

def digit (n : Nat) : UInt8 := UInt8.ofNat (if n < 10 then 48+n else 87+n)
def pair (b : UInt8) : Octets := [digit (b.toNat / 16),digit (b.toNat % 16)]
def encode (bs : Octets) : Octets := bs.flatMap pair
def stem (d : Digest) := encode d.val

def lower (c : UInt8) := (48 ≤ c.toNat ∧ c.toNat ≤ 57) ∨ (97 ≤ c.toNat ∧ c.toNat ≤ 102)

theorem digits {n} (small : n < 16) : lower (digit n) := by
  unfold lower digit
  split <;> simp <;> omega

theorem hex_shape (bs : Octets) :
    (encode bs).length = 2*bs.length ∧ ∀ c ∈ encode bs, lower c := by
  induction bs with
  | nil => exact ⟨rfl,by simp [encode]⟩
  | cons b bs ih =>
    change (pair b ++ encode bs).length = _ ∧ ∀ c ∈ pair b ++ encode bs, lower c
    constructor
    · simp [pair,ih.1]; omega
    · intro c h
      simp only [List.mem_append,pair,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with (rfl | rfl) | mem
      · exact digits (by have h := b.toNat_lt; omega)
      · exact digits (by omega)
      · exact ih.2 _ mem

inductive Role where
  | value | temp
  deriving DecidableEq, Repr

def suffix : Role → Octets
  | .value => [46,107,118]
  | .temp => [46,107,118,46,116,109,112]

def leaf (s : Octets) (r : Role) := s ++ suffix r

theorem leaf_shape (d : Digest) (r : Role) :
    (leaf (stem d) r).length = (if r = .value then 67 else 71) ∧
    ∀ b ∈ leaf (stem d) r, b ≠ 0 ∧ b ≠ 47 := by
  constructor
  · cases r <;> simp [leaf,suffix,stem,(hex_shape d.val).1,d.property]
  · intro b h
    rcases List.mem_append.mp h with mem | mem
    · have ok := (hex_shape d.val).2 b mem
      unfold lower at ok
      constructor <;> intro eq <;> subst b <;> simp at ok
    · cases r with
      | value =>
        simp [suffix] at mem
        rcases mem with rfl | rfl | rfl <;> decide
      | temp =>
        simp [suffix] at mem
        rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Slots are distinguished by the actual rendered bytes. No uniqueness
    of the mapping from input keys to digests is assumed. -/
theorem distinct {s t : Octets} {r u : Role} :
    leaf s r = leaf t u ↔ s = t ∧ r = u := by
  constructor
  · intro eq
    have last := congrArg List.getLast? eq
    have same : r = u := by
      cases r <;> cases u <;> simp [leaf,suffix,List.getLast?_append] at last ⊢
    subst u
    exact ⟨List.append_cancel_right eq,rfl⟩
  · rintro ⟨rfl,rfl⟩
    rfl

end KvIdentity
