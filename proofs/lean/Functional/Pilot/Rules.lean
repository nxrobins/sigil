import Functional.Pilot.Echo

namespace Functional.Pilot

/-- Generate obligations backwards from a bounded segment's postcondition.
    An invalid fetch or guest fault generates False. A return or an unpaid
    loop header ends the path immediately. -/
def conditions (p : Program) (post : Transition → Prop) : Nat → State → Prop
  | 0, s => post (.next s)
  | n+1, s =>
    match fetch p s.frame with
    | none => False
    | some op =>
      match exec s op with
      | .next t => conditions p post n t
      | .done v t => post (.done v t)
      | .failed .exhausted t => post (.failed .exhausted t)
      | .failed _ _ => False

theorem conditions_sound {p : Program} {post : Transition → Prop} {s : State} {n : Nat}
    (h : conditions p post n s) : post (run p n s) := by
  induction n generalizing s with
  | zero => exact h
  | succ n ih =>
    rw [conditions] at h
    rw [run, step]
    cases hf : fetch p s.frame <;> simp only [hf] at h
    rename_i op
    cases he : exec s op <;> simp only [he] at h ⊢
    · exact ih h
    · exact h
    · rename_i fault t
      cases fault <;> first | exact h | contradiction

/-- Assignment, arithmetic and load rules may be applied for one operation
    at a time, or composed by kernel reduction of the generated conditions. -/
theorem checked {p : Program} {n : Nat} {s : State} {r : Transition}
    (h : conditions p (fun t => t = r) n s) : run p n s = r :=
  conditions_sound h

def resume (p : Program) (k : Nat) : Transition → Transition
  | .next s => run p k s
  | other => other

theorem sequence (p : Program) (s : State) (n k : Nat) :
    run p (n + k) s = resume p k (run p n s) := by
  induction n generalizing s with
  | zero => simp [run, resume]
  | succ n ih =>
    rw [Nat.succ_add, run, run]
    cases step p s <;> simp [resume, ih]

theorem after {p : Program} {s t : State} {n : Nat}
    (h : run p n s = .next t) (k : Nat) : run p (n+k) s = run p k t := by
  rw [sequence, h, resume]

abbrev word (n : Nat) := BitVec.ofNat 64 n

theorem signed_small (n : Nat) (h : n ≤ 4096) : (word n).toInt = (n : Int) := by
  have hv : (word n).toNat = n := by simp [word]; omega
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [hv]; omega), hv]

theorem lt_small {i n : Nat} (hi : i < n) (hn : n ≤ 4096) :
    flag ((word i).slt (word n)) = 1 := by
  simp [flag, BitVec.slt_iff_toInt_lt, signed_small n hn, signed_small i (by omega), hi]

theorem byte_equal (b : UInt8) :
    flag (word b.toNat == 10) = (if b = 10 then 1 else 0) := by
  have eq : word b.toNat = 10#64 ↔ b = 10 := by
    constructor
    · intro h
      have he := congrArg BitVec.toNat h
      change b.toNat % 2^64 = 10 at he
      have hb := b.toNat_lt
      have hsmall : b.toNat = 10 := by omega
      exact UInt8.toNat_inj.mp hsmall
    · rintro rfl
      rfl
  simp [flag, eq]

theorem read_at (xs : Array UInt8) (i : Nat) (hi : i < xs.size) (hx : xs.size ≤ 4096) :
    (⟨xs⟩ : Store).read ((word base + word i).toNat % 2^32) = some xs[i] := by
  have hw : (word base + word i).toNat % 2^32 = base + i := by
    simp [word, base, BitVec.toNat_add]
    omega
  rw [hw]
  simp [Store.read, hi]

end Functional.Pilot
