import Functional.Pilot.Check

namespace Functional.Pilot

inductive Violation where
  | wrongOutput | returnedError | exhausted | divideZero | fault
deriving Repr, DecidableEq

/-- A concrete refutation uses the public budget n+1 and an adequate
    interpreter bound. Decline to classify an unfinished execution. -/
def violation (xs : Array UInt8) : Transition → Option Violation
  | .done v t =>
    match output t v with
    | none => if v.toNat ≥ 2^63 then some .returnedError else some .fault
    | some ys => if ys = firstLine xs then none else some .wrongOutput
  | .failed .exhausted _ => some .exhausted
  | .failed .divideZero _ => some .divideZero
  | .failed _ _ => some .fault
  | .next _ => none

def counterexample (p : Program) (xs : Array UInt8) : Option Violation :=
  if xs.size ≤ 4096 then
    violation xs (run p (20 * (xs.size+1)) (initial p xs (xs.size+1)))
  else none

theorem counterexample_sound {p : Program} {xs : Array UInt8} {bad : Violation}
    (h : counterexample p xs = some bad) :
    xs.size ≤ 4096 ∧ ¬ Meets p xs (xs.size+1) (20 * (xs.size+1)) := by
  unfold counterexample at h
  split at h
  · rename_i hx
    refine ⟨hx, fun m => ?_⟩
    have hf : cost xs ≤ xs.size + 1 := Nat.succ_le_succ (firstLF_bound xs)
    have outcome := m.2
    rw [if_pos hf] at outcome
    obtain ⟨t, v, hr, _, ho, _⟩ := outcome
    rw [hr, violation, ho] at h
    simp at h
  · contradiction

theorem refuted {p : Program} {xs : Array UInt8} {bad : Violation}
    (h : counterexample p xs = some bad) :
    ¬ LineContract p ∧ verifiedLine p = false := by
  obtain ⟨hx, hm⟩ := counterexample_sound h
  have hn : ¬ LineContract p := fun hc => hm (hc xs hx _ _ (Nat.le_refl _))
  exact ⟨hn, Bool.eq_false_iff.mpr (fun hv => hn (verifiedLine_sound hv))⟩

inductive Mutation where
  | omit | empty | stuck | error | trap
deriving DecidableEq, Repr

-- Match the complete encoded bodies of the negative controls during replay.
def wrongCode : Mutation → Program
  | .omit =>
    ⟨[.i64,.i64,.i64,.flag,.flag] ++ List.replicate 10 .i64,
     [[.lit 2 0, .jump 1],
      [.lt 3 2 1, .loop 3 2 3],
      [.add 6 0 2, .load8 5 6, .lit 7 10, .eq 4 5 7, .branch 4 4 5 7],
      [.lit 14 4294967296, .mul 13 0 14, .add 12 13 1, .ret 12],
      [.lit 10 4294967296, .mul 9 0 10, .add 8 9 2, .ret 8],
      [.jump 6],
      [.lit 11 1, .add 2 2 11, .jump 1]]⟩
  | .empty => ⟨[.i64,.i64,.i64], [[.lit 2 0, .ret 2]]⟩
  | .stuck =>
    let p := lineCode .normal
    { p with blocks := p.blocks.set 6 [.lit 13 0, .add 2 2 13, .jump 1] }
  | .error => ⟨List.replicate 5 .i64, [[.lit 3 0, .lit 4 1, .sub 2 3 4, .ret 2]]⟩
  | .trap => ⟨List.replicate 4 .i64, [[.sub 3 1 1, .divS 2 0 3, .ret 2]]⟩

def witness : Mutation → Array UInt8
  | .omit => #[10]
  | _ => #[97]

def obligation : Mutation → Violation
  | .omit | .empty => .wrongOutput
  | .stuck => .exhausted
  | .error => .returnedError
  | .trap => .divideZero

set_option maxHeartbeats 1000000 in
theorem bad_run (m : Mutation) :
    counterexample (wrongCode m) (witness m) = some (obligation m) := by
  cases m <;> decide +kernel

theorem wrong_rejected (m : Mutation) :
    ¬ LineContract (wrongCode m) ∧ verifiedLine (wrongCode m) = false :=
  refuted (bad_run m)

set_option maxHeartbeats 1000000 in
theorem wrong_images_distinct (m : Mutation) (l : Layout) :
    encode (wrongCode m) ≠ encode (lineCode l) := by
  cases m <;> cases l <;> decide +kernel

theorem wrong_image_rejected (m : Mutation) :
    checkLine (encode (wrongCode m)).toByteArray = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  unfold checkLine at h
  cases hd : decode (encode (wrongCode m)).toByteArray with
  | none => simp [hd] at h
  | some p =>
    have he := (decoder_sound hd).2
    rw [List.toList_data_toByteArray] at he
    simp only [hd, verifiedLine, decide_eq_true_eq] at h
    rcases h with rfl | rfl
    · exact wrong_images_distinct m .normal he.symm
    · exact wrong_images_distinct m .early he.symm

/-- The two extra arithmetic operations are diagnostic only, at any
    position in any block of any candidate image. -/
theorem no_diagnostic_ops {raw : ByteArray} {p : Program} (hd : decode raw = some p)
    {block : List Op} (hb : block ∈ p.blocks) (x y z : Nat) :
    Op.sub x y z ∉ block ∧ Op.divS x y z ∉ block := by
  constructor <;> intro hop
  all_goals have hv := checked_operation (decoder_sound hd).1 hb hop
  all_goals simp [Op.checked] at hv

/-- The sufficient-budget failure really is a repeated read of byte zero. -/
theorem stalled_prefix :
    let p := wrongCode .stuck
    let xs := witness .stuck
    let t := (run p 40 (initial p xs 2)).finalState
    visible t.trace = [.read 1024 97, .debit, .read 1024 97, .debit] := by
  decide +kernel

end Functional.Pilot
