import ExpressionWasm.Outcome

namespace ExpressionWasm
open Expressions.Air
open BufferCore (State World Heap Event Regs Phase put finish Legal Protected Exit word base
  invalid assign Bin Sections Ty Word Failed start)
open BufferWasm (Val Locals Stack Store Result memory locals initialLocals install kind value
  initial_locals initial_store local_read bit)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

open Expressions (bound)
open ExpressionTyped (duration fee steps cap instanceAt terminal limit stabilized)

theorem terminates_as (t) {xs : Array UInt8} (hx : xs.size ≤ bound) (b) :
    ∃ z, final t xs b = .halt z (memory (terminalWorld t xs b)) ∧
      ((∃ v, z = .returned v) ∨ z = .exhausted) := by
  have h := outcome t hx b
  dsimp only at h
  split at h
  · obtain ⟨v,eq,_⟩ := h
    exact ⟨_,eq,.inl ⟨v,rfl⟩⟩
  exact ⟨_,h.1,.inr rfl⟩

theorem no_trap (t) {xs : Array UInt8} (hx : xs.size ≤ bound) (b n w) :
    run t xs b n ≠ .halt .trap w ∧
    ∀ j, run t xs b n ≠ .halt (.forbidden j) w := by
  obtain ⟨z,h,good⟩ := terminates_as t hx b
  simp only [ne_eq,halt_iff t hx,h,VM.halt.injEq]
  rcases good with ⟨v,rfl⟩|rfl <;> simp

def SafeImport (j : Nat) (s : Stack) (w : Store) : Prop :=
  (j = 0 ∧ ∃ rest, s = .i32 1 :: rest) ∨
  (j = 4 ∧ ∃ n : BitVec 32, ∃ rest, s = .i32 n :: rest ∧
    n.toNat < 2^31 ∧ w.bump+n.toNat ≤ 65536)

theorem import_args (t) {xs : Array UInt8} (hx : xs.size ≤ bound)
    {b n j k ls r s w}
    (h : run t xs b n = .live ⟨.op (.basic (.call j)) k,ls⟩ r s w) : SafeImport j s w := by
  obtain ⟨no,deny⟩ := no_trap t hx b (n+1) w
  specialize deny j
  unfold run at *
  rw [compose,h] at no deny
  simp only [walk,step,action] at no deny
  match j with
  | 0 =>
    cases s with
    | nil => exact False.elim (deny rfl)
    | cons v rest =>
      cases v with
      | i64 => exact False.elim (deny rfl)
      | i32 a =>
        by_cases one : a = 1#32
        · exact .inl ⟨rfl,rest,by rw [one];rfl⟩
        simp [BufferWasm.action,one,resume] at no
  | 4 =>
    cases s with
    | nil => exact False.elim (deny rfl)
    | cons v rest =>
      cases v with
      | i64 => exact False.elim (deny rfl)
      | i32 a =>
        by_cases room : a.toNat < 2^31 ∧ w.bump+a.toNat ≤ 65536
        · exact .inr ⟨rfl,a,rest,rfl,room⟩
        simp [BufferWasm.action,room,resume] at no
  | 1 | 2 | 3 | _+5 => exact False.elim (deny rfl)

theorem exhausted (t) {xs : Array UInt8} (hx : xs.size ≤ bound) (b n w) :
    run t xs b n = .halt .exhausted w ↔
      b < fee t xs ∧ finishTime t xs b ≤ n ∧ w = memory (terminalWorld t xs b) := by
  rw [halt_iff t hx]
  have h := outcome t hx b
  dsimp only at h
  split at h
  · rename_i paid
    obtain ⟨v,done,_⟩ := h
    simp [done,Nat.not_lt_of_ge paid]
  · rename_i short
    simp [h.1,Nat.lt_of_not_ge short,eq_comm]

theorem running_iff (t) {xs : Array UInt8} (hx : xs.size ≤ bound) (b n) :
    Running (run t xs b n) ↔ n < finishTime t xs b := by
  refine ⟨fun h => ?_,no_early t hx b _ n⟩
  obtain ⟨z,eq,_⟩ := terminates_as t hx b
  exact Nat.lt_of_not_ge fun le => h z _ ((finite t hx b n le).trans eq)

end ExpressionWasm
