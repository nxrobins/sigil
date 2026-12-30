import Functional.Wasm.Line

namespace Functional.Wasm

open Pilot

def observe : Transition → Option Config
  | .done v t => some ⟨.halt (.returned v),t.fuel,visible t.trace⟩
  | .failed .exhausted t => some ⟨.halt .exhausted,t.fuel,visible t.trace⟩
  | _ => none

def expected : Subject → Array UInt8 → Nat → Config
  | .echo, xs, f => ⟨.halt (.returned (packed xs.size)),f,[.returned (packed xs.size)]⟩
  | .line _, xs, f => answer xs f

def nAir (xs : Array UInt8) := 20 * (xs.size + 1)
def nWasm (xs : Array UInt8) := 48 * (xs.size + 1)

def air (s : Subject) (xs : Array UInt8) (budget n : Nat) :=
  run (source s) n (initial (source s) xs budget)

def metered (s : Subject) (xs : Array UInt8) (budget n : Nat) :=
  Lowering.execute (Lowering.lower (source s)) n (.aligned (.next (initial (source s) xs budget)))

def wasm (s : Subject) (xs : Array UInt8) (budget n : Nat) :=
  walk xs n (start (body s) xs budget)

theorem expected_halts (s : Subject) (xs : Array UInt8) (budget : Nat) :
    (∃ v, (expected s xs budget).pc = .halt (.returned v)) ∨
      (expected s xs budget).pc = .halt .exhausted := by
  cases s <;> simp [expected, answer]
  split <;> simp

theorem air_result (s : Subject) (xs : Array UInt8) (hx : xs.size ≤ 4096) (budget n : Nat)
    (hn : nAir xs ≤ n) : observe (air s xs budget n) = some (expected s xs budget) := by
  cases s with
  | echo =>
    unfold nAir at hn
    obtain ⟨t, hr, _, ht, hf⟩ := echo_steps xs budget (n-4)
    rw [Nat.sub_add_cancel (show 4 ≤ n by omega)] at hr
    simp [air, source, hr, observe, ht, hf, visible, expected]
  | line l =>
    have hp := (line_correct l xs hx budget n hn).2
    simp only [air, source, expected, answer]
    split at hp
    · rename_i hb
      obtain ⟨t,v,hr,hv,_,_,hf,ht⟩ := hp
      have hv' : v = packed (resultSize xs) := by
        apply BitVec.eq_of_toNat_eq
        rw [packed_exact (resultSize xs) (Nat.le_trans (Nat.min_le_right _ _) hx), hv]
        rfl
      rw [if_pos hb, hr, hv', observe, ht, show t.fuel = budget-cost xs by omega]
    · rename_i hb
      obtain ⟨t,hr,_,hf,ht,_⟩ := hp
      rw [if_neg hb, hr, observe, ht, hf]

theorem wasm_result (s : Subject) (xs : Array UInt8) (hx : xs.size ≤ 4096) (budget n : Nat)
    (hn : nWasm xs ≤ n) : wasm s xs budget n = expected s xs budget := by
  cases s with
  | echo =>
    unfold nWasm at hn
    have h := echo_walk xs budget (n-12)
    rw [Nat.sub_add_cancel (show 12 ≤ n by omega)] at h
    exact h
  | line l => exact line_walk l xs hx budget n hn

theorem retire (s : Subject) (xs : Array UInt8) (hx : xs.size ≤ 4096) (budget : Nat) :
    ∀ t, air s xs budget (nAir xs) ≠ .next t := by
  intro t eq
  have h := air_result s xs hx budget (nAir xs) (Nat.le_refl _)
  simp [eq, observe] at h

theorem metered_result (s : Subject) (xs : Array UInt8) (hx : xs.size ≤ 4096)
    (budget n : Nat) (hn : 2 * nAir xs ≤ n) :
    metered s xs budget n = .aligned (air s xs budget (nAir xs)) :=
  Lowering.terminal_agreement _ _ _ _ hn (retire s xs hx budget)

theorem validated_execution {s : Subject} {a0 a1 a2 selection inner outer : ByteArray}
    (h : check s a0 a1 a2 selection inner outer = true)
    (xs : Array UInt8) (hx : xs.size ≤ 4096) (budget m n : Nat)
    (hm : 2 * nAir xs ≤ m) (hn : nWasm xs ≤ n) :
    ∃ p b, decode a0 = some p ∧ a1 = a0 ∧ a2.data.toList = Lowering.imageBytes (Lowering.lower p) ∧
      selection.data.toList = entry ∧ outer.size = 0 ∧
      readModule inner.data.toList = some b ∧ valid b = true ∧
      p = source s ∧ b = body s ∧
      let t := run p (nAir xs) (initial p xs budget)
      let w := walk xs n (start b xs budget)
      Lowering.execute (Lowering.lower p) m (.aligned (.next (initial p xs budget))) = .aligned t ∧
      observe t = some w ∧ w = expected s xs budget := by
  obtain ⟨ha, he, ho, hb, _, hv⟩ := checked h
  obtain ⟨hd, h1, _, h2⟩ := Lowering.validated ha
  have hw := wasm_result s xs hx budget n hn
  exact ⟨source s, body s, hd, h1, h2, he, ho, hb, hv, rfl, rfl,
    metered_result s xs hx budget m hm,
    (air_result s xs hx budget (nAir xs) (Nat.le_refl _)).trans (congrArg some hw.symm), hw⟩

end Functional.Wasm
