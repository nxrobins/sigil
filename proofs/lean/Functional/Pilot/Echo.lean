import Functional.Machine

namespace Functional.Pilot

/-- The whole A0 program for the observed echo entry, with no calls or prelude.
    Replay checks these instructions against section 6 of the fresh artifact. -/
def echo : Program := ⟨[.i64, .i64, .i64, .i64, .i64],
    [[.lit 4 4294967296, .mul 3 0 4, .add 2 3 1, .ret 2]]⟩

/-- The abstract guest uses wrapping words. The ABI claims below are about
    their actual natural values, including the sign and pointer fields. -/
def packed (k : Nat) : Word := BitVec.ofNat 64 base * 4294967296 + BitVec.ofNat 64 k

theorem packed_exact (k : Nat) (h : k ≤ 4096) :
    (packed k).toNat = base * 2^32 + k := by
  simp [packed, base, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem packed_output (t : State) (k : Nat) (hk : k ≤ t.memory.bytes.size)
    (h : k ≤ 4096) : output t (packed k) = some (t.memory.bytes.extract 0 k) := by
  have hw := packed_exact k h
  unfold base at hw
  have hn : (packed k).toNat < 2^63 := by omega
  have hi : (packed k).toNat / 2^32 = base := by unfold base; omega
  have hl : (packed k).toNat % 2^32 = k := by omega
  by_cases hz : k = 0
  · subst k
    simp [output, hn, hl, guard]
  · simp [output, hn, hl, hz, hi, hk, guard]

set_option maxHeartbeats 500000 in
/-- A concrete accepted encoding rules out vacuity. Use kernel reduction,
    with no native evaluation axiom. -/
theorem echo_decodes : decode (encode echo).toByteArray = some echo := by decide +kernel

theorem echo_steps (xs : Array UInt8) (budget extra : Nat) :
    ∃ t, run echo (extra + 4) (initial echo xs budget) = .done (packed xs.size) t ∧
      t.memory.bytes = xs ∧ t.trace = [.returned (packed xs.size)] ∧ t.fuel = budget := by
  exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- The exact decoded echo always returns the input in four A0 steps.
    No read, transfer or debit occurs. The returned value decodes to the
    original bytes even on the zero-length path. -/
theorem echo_correct {raw : ByteArray} (hd : decode raw = some echo)
    (xs : Array UInt8) (h : xs.size ≤ 4096) (budget extra : Nat) :
    (initial echo xs budget).validStart echo xs budget ∧
    ∃ t v, run echo (extra + 4) (initial echo xs budget) = .done v t ∧
      v.toNat = 1024 * 2^32 + xs.size ∧ output t v = some xs ∧
      t.memory.bytes = xs ∧ t.trace = [.returned v] ∧ t.fuel = budget := by
  obtain ⟨t, hr, hm, ht, hb⟩ := echo_steps xs budget extra
  refine ⟨valid_launch budget (decoder_sound hd).1 h,
    t, packed xs.size, hr, packed_exact _ h, ?_, hm, ht, hb⟩
  rw [packed_output t xs.size (by simp [hm]) h, hm, Array.extract_size]

end Functional.Pilot
