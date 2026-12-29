import Functional.Wasm.Binary

namespace ActorCounter

abbrev Bytes := List UInt8
def modulus : Nat := 18446744073709551616
def signedSteps (word : Nat) : Nat := if word < 9223372036854775808 then word else 0

/-- The wire format has two little-endian i64 fields and no padding. -/
def emit : Nat → Nat → Bytes
  | 0, _ => []
  | n+1, v => v.toUInt8 :: emit n (v / 256)

def decode : Bytes → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * decode bs

theorem emit_size (n v) : (emit n v).length = n := by
  induction n generalizing v <;> simp_all [emit]

theorem decode_emit (n v) (limit : v < 256 ^ n) : decode (emit n v) = v := by
  induction n generalizing v with
  | zero => simp [emit,decode]; simp at limit; omega
  | succ n ih =>
    rw [Nat.pow_succ] at limit
    have small : v / 256 < 256 ^ n := (Nat.div_lt_iff_lt_mul (by decide)).mpr limit
    rw [emit,decode,ih _ small]
    simp
    omega

theorem in_range (bs) : decode bs < 256 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    rw [decode,List.length_cons,Nat.pow_succ]
    have h := b.toNat_lt
    omega

theorem emit_decode (bs) : emit bs.length (decode bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,decode,emit]
    have lt := b.toNat_lt
    have eq : (b.toNat + 256 * decode bs) / 256 = decode bs := by omega
    rw [eq,ih]
    congr 1
    apply UInt8.toNat_inj.mp
    simp

def pack (expected steps : Nat) := emit 8 expected ++ emit 8 steps

def parse (bs : Bytes) : Option (Nat × Nat) :=
  if bs.length = 16 then some (decode (bs.take 8), decode (bs.drop 8)) else none

theorem parse_pack {x y} (a : x < modulus) (b : y < modulus) :
    parse (pack x y) = some (x,y) := by
  have sizes := emit_size 8 x
  have u := decode_emit 8 x a
  have v := decode_emit 8 y b
  unfold parse pack
  rw [if_pos (by simp [emit_size]),List.take_left' sizes,List.drop_left' sizes,u,v]

theorem canonical {bs x y} (ok : parse bs = some (x,y)) :
    x < modulus ∧ y < modulus ∧ pack x y = bs := by
  unfold parse at ok
  split at ok
  · next len =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
      have l : (bs.take 8).length = 8 := by simp [len]
      have r : (bs.drop 8).length = 8 := by simp [len]
      have left := in_range (bs.take 8)
      have right := in_range (bs.drop 8)
      have a := emit_decode (bs.take 8)
      have b := emit_decode (bs.drop 8)
      rw [l] at left a
      rw [r] at right b
      exact ⟨left,right,by rw [pack,a,b,List.take_append_drop]⟩
  contradiction

end ActorCounter
