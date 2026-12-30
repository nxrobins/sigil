import Fallible.Audit

open Fallible
namespace ResultLowering

-- Decode only the ABI of this tool. An empty slice points at the input.
-- This reader checks that a one-byte slice is last in fresh storage.
-- Only the proof of its actual address establishes separation from the
-- records. This is not a validator of arbitrary untrusted results.
def readback (n : Nat) (fresh : List Nat) : Value → Option (List Nat)
  | .scalar w =>
    let p := w / 4294967296
    let len := w % 4294967296
    let base := 1024 + n
    if w ≥ 2^63 || base + fresh.length > 65536 then none
    else if len = 0 ∧ p = 1024 then some []
    else if len = 1 ∧ base ≤ p ∧ p + 1 = base + fresh.length then
      some (fresh.drop (p - base))
    else none
  | _ => none

-- Only an actual return with no unpaid event may publish bytes.
def publish (n b m : Nat) (a : Answer) : Option (List Nat) :=
  let t := settle b m a.events
  if t.pending = none then readback n (heap t.committed) a.value else none

def need (xs : Input) : Nat := (classify xs).storage + (requested xs).length

theorem space (xs : Input) : demand .aligned (classify xs) = need xs := by
  rw [need,answer]
  cases classify xs <;> rfl

theorem limit (xs : Input) :
    (classify xs).credits ≤ 7 ∧ need xs ≤ 37 ∧
      (need xs > 36 ↔ (classify xs).valid = true) := by
  rw [← space]
  cases classify xs <;> simp [Route.valid,Route.credits,demand,Route.storage,emitOn]

theorem packed_address (xs : Input) :
    let p := predict .aligned xs
    packed xs p / 4294967296 =
      if (classify xs).valid then 1024 + xs.length + (classify xs).storage else 1024 := by
  simp only [packed,corrected_output,answer,(charges .aligned xs).2,scaled_exact]
  cases classify xs <;> simp [Route.valid,Route.storage,demand,emitOn] <;> omega

theorem recover (xs : Input) (h : xs.length ≤ 4096) :
    let p := predict .aligned xs
    readback xs.length (heap p.trace) (.scalar (packed xs p)) = some (requested xs) := by
  have safe := one_page xs .aligned h
  have word := feasible_word xs .aligned h
  have tail := stored xs .aligned
  dsimp only at tail
  rw [corrected_output] at tail
  have len := heap_width (predict .aligned xs).trace
  rw [(charges .aligned xs).2] at len
  simp only [readback,packed_address,pack_length,corrected_output,
    Nat.not_le_of_lt word,Nat.not_lt_of_le safe,decide_false,Bool.false_or,Bool.false_eq_true,
    if_false]
  rw [answer] at tail ⊢
  cases hk : (classify xs).valid <;> simp [hk] at tail ⊢
  · have amt : demand .aligned (classify xs) = (classify xs).storage + 1 := by
      rw [space,need,answer,if_pos hk]
      rfl
    rw [len,amt]
    simpa [Nat.add_assoc] using tail

theorem observation (xs : Input) (h : xs.length ≤ 4096) (b m) :
    publish xs.length b m (encodeAnswer xs (predict .aligned xs)) =
      if (classify xs).credits ≤ b ∧ need xs ≤ m then some (requested xs) else none := by
  simp only [publish,encodeAnswer]
  have done := completed b m (predict .aligned xs).trace
  rw [Fits,(charges .aligned xs).1,(charges .aligned xs).2,space] at done
  split
  · rename_i paid
    rw [if_pos (done.mp paid),(ordered _ _ _).endRule paid]
    exact recover xs h
  · rename_i unpaid
    rw [if_neg (mt done.mpr unpaid)]

theorem edge (xs : Input) (h : xs.length ≤ 4096) :
    let a := encodeAnswer xs (predict .aligned xs)
    publish xs.length 7 37 a = some (requested xs) ∧
      (publish xs.length 7 36 a = none ↔ (classify xs).valid = true) := by
  obtain ⟨hf,hm,cut⟩ := limit xs
  simp [observation xs h,hf,hm,← cut]

theorem payload_controls :
    readback 2 [7] (.scalar (1025 * 4294967296 + 1)) = none ∧
    readback 2 [7,8] (.scalar (1026 * 4294967296 + 1)) = none ∧
    readback 2 [7] (.scalar (1026 * 4294967296 + 2)) = none ∧
    readback 2 [7] (.scalar (1026 * 4294967296 + 1)) = some [7] ∧
    readback 2 [] (.scalar (1024 * 4294967296)) = some [] := by decide +kernel

end ResultLowering
