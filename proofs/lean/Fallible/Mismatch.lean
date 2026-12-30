import Fallible.Cost

namespace Fallible

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem actual_output (xs) : (predict .actual xs).output =
    if xs.length < 2 ∨ (classify xs).valid then [] else [(classify xs).payload] := by
  have h := small xs
  match xs with
  | [] | [_] => rfl
  | a::b::t =>
    have long := has_digits a b t
    have enough : ¬ (a::b::t).length < 2 := by simp
    simp only [predict,enough,false_or]
    generalize classify (a::b::t) = k at *
    cases k <;> simp [terminal,Plan.prepend,Route.valid,Route.payload,emitOn] at * <;> omega

theorem disagrees (xs) : (predict .actual xs).output = requested xs ↔ xs.length < 2 := by
  rw [actual_output,answer]
  by_cases small : xs.length < 2
  · match xs with
    | [] | [_] => simp [classify,Route.valid]
    | _::_::_ => simp at small; omega
  cases (classify xs).valid <;> simp [small]

theorem differs_on_return {xs b m out}
    (enough : 2 ≤ xs.length)
    (returns : visible (predict .actual xs) b m = some out) :
    out ≠ requested xs := by
  rw [supply] at returns
  split at returns
  · exact Option.some.inj returns ▸ mt (disagrees xs).mp (Nat.not_lt.mpr enough)
  contradiction

theorem corrected_output (xs) : (predict .aligned xs).output = requested xs := by
  rw [aligned,typed_contract]

theorem distinct_outcomes {xs b m}
    (enough : 2 ≤ xs.length) (credit : 7 ≤ b) (room : 37 ≤ m) :
    visible (predict .actual xs) b m ≠ visible (predict .aligned xs) b m := by
  rw [funded xs credit room,funded xs credit room,corrected_output]
  exact fun h => Nat.not_lt.mpr enough ((disagrees xs).mp (Option.some.inj h))

-- Return equality as an answer is stronger than comparing a projection
-- of the body. The two ABIs differ in length as well as contents.
theorem pack_length {v xs} : packed xs (predict v xs) % 4294967296 =
    (predict v xs).output.length := by
  have h : (predict v xs).output.length ≤ 1 := by
    cases v with
    | actual => rw [actual_output]; split <;> simp
    | aligned => rw [corrected_output,answer]; split <;> simp
  generalize (predict v xs) = q at *
  unfold packed
  cases hq : q.output with
  | nil => simp [scaled_exact]
  | cons a l =>
    rw [hq] at h
    simp only [List.length_cons] at h
    simp [scaled_exact,Nat.add_mod,show l.length = 0 by omega]

theorem unequal_packing {xs : Input} (h : 2 ≤ xs.length) :
    packed xs (predict .actual xs) ≠ packed xs (typedRun xs) := by
  rw [← aligned]
  intro eq
  have len := congrArg (· % 4294967296) eq
  rw [pack_length,pack_length,corrected_output,actual_output,answer] at len
  cases hx : (classify xs).valid <;> simp [hx,Nat.not_lt.mpr h] at len

theorem no_refinement {xs : Input} (h : 2 ≤ xs.length) :
    run emitted xs ≠ some (encodeAnswer xs (typedRun xs)) := by
  rw [show emitted = tests .actual by rfl,execute]
  intro e
  exact unequal_packing h (Value.scalar.inj (congrArg Answer.value (Option.some.inj e)))

theorem both_reads (v a b tail) :
    (predict v (a::b::tail)).trace.take 3 = enter a.val b.val := rfl

theorem equivalent_layout (d : Tests) :
    valid .result .result d.layout = true ↔ d = shadow := by
  cases d
  simp [valid,Tests.layout,convention,shadow]

end Fallible
