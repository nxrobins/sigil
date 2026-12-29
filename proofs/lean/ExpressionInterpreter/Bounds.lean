import ExpressionInterpreter.Loop

namespace ExpressionInterpreter
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase start assign finish Legal Protected Exit word base)
open ExpressionCompiler (region region_append region_preserve region_write extract live
  finishWord value lt ge plus previous less equal collect collected_literal fromRight
  shr BadHead classify broken step_drop next_token no_fault denied_heap replayHeap)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

-- Assign ten credits to each saved word below the top. A binary
-- operator consumes nine. A malformed return with a singleton
-- needs a failing tag and saves at least nine on that final byte.
theorem tail_bound (n : Nat) (bs : Bytes) (s : List Word)
    (space : bs.length ≤ n) (nonempty : 1 ≤ s.length) :
    1 ≤ bill n bs s ∧ bill n bs s ≤ 19*bs.length + 10*s.length + 19 ∧
      (resume bs s = bad → bill n bs s + 19 ≤ 19*bs.length + 10*s.length) := by
  induction n generalizing bs s with
  | zero =>
    have nil := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero space)
    subst bs
    rw [bill,last]
    match s with
    | [] => contradiction
    | [x] =>
      have hi : count x.toInt.natAbs ≤ 19 := (positions x).2
      have ne : line x ≠ bad := by
        intro e
        have := (length_line x).1
        rw [e] at this
        contradiction
      simp [answer,finalCost,ne] <;> omega
    | _::_::_ => simp [answer,finalCost] <;> omega
  | succ n ih =>
    match bs with
    | [] =>
      have eq : bill (n+1) [] s = bill n [] s := by cases n <;> rfl
      rw [eq];exact ih _ _ (by simp) nonempty
    | x::bs =>
      have endPrice : popCost s ≤ 9*s.length := by
        match s with
        | [] => contradiction
        | [_] => exact Nat.le_refl _
        | _::_::_ => simp only [popCost,List.length_cons];omega
      rcases classify x bs with h|⟨t,tail,e⟩
      · rw [bill,broken h]
        simp only [failureCost,List.length_cons]
        split <;> omega
      rw [e,bill,head_ok,List.length_append]
      rw [e,List.length_append] at space
      have pos := token_size t
      dsimp only
      cases ok : evalOp s t with
      | none => dsimp only;omega
      | some j =>
        dsimp only
        rw [resume_more ok]
        have transfer := (depth ok).2
        have rest := ih tail j (by omega) transfer.2
        refine ⟨by omega,by omega,fun h => ?_⟩
        have := rest.2.2 h
        omega

theorem bounded_fee {xs : Bytes} (small : xs.length ≤ bound) :
    1 ≤ fee xs ∧ fee xs ≤ 77692 ∧ (interpret xs = bad → fee xs ≤ 77654) := by
  unfold bound at small
  rw [←original,fee]
  match xs with
  | [] => exact ⟨by decide,by decide,fun _ => by decide⟩
  | x::xs =>
    rcases classify x xs with h|⟨t,tail,e⟩
    · rw [List.length_cons,bill,broken h]
      simp only [failureCost,popCost]
      split <;> omega
    rw [e,List.length_append] at small ⊢
    have pos := token_size t
    have step : ∀ len, bill (len+1) (t.bytes++tail) [] =
        match evalOp [] t with
        | none => popCost []+1
        | some j => price t + bill len tail j := by
      intro len; rw [bill,head_ok];rfl
    obtain ⟨n,eq⟩ : ∃ n, t.bytes.length+tail.length = n+1 := ⟨_,(Nat.sub_add_cancel (by omega)).symm⟩
    rw [eq,step]
    cases t with
    | one op => cases op <;> exact ⟨Nat.le_refl _,by change 1 ≤ 77692;decide,fun _ => by change 1 ≤ 77654;decide⟩
    | two op => cases op <;> exact ⟨Nat.le_refl _,by change 1 ≤ 77692;decide,fun _ => by change 1 ≤ 77654;decide⟩
    | lit v =>
      have size : (Token.lit v).bytes.length = 9 := rfl
      have rest := tail_bound n tail [v] (by omega) (Nat.le_refl _)
      have ok : evalOp [] (.lit v) = some [v] := rfl
      rw [resume_more ok,ok]
      simp only [List.length_cons,List.length_nil,price] at rest ⊢
      refine ⟨by omega,by omega,fun h => ?_⟩
      have := rest.2.2 h
      omega

end ExpressionInterpreter
