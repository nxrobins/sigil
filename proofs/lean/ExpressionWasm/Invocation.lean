import ExpressionWasm.Bounds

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

open BufferWasm (Request bindEntry expected bound_iff)
open Functional.Wasm.Spec (pilot)

-- The request selects an exact inner module and a fixed ordered host
-- interface. A successful model launch confers no authority.
def launch (t : Guest) (raw : Functional.Wasm.Bytes) (q : Request)
    (xs : Array UInt8) (b : Nat) : Option VM := do
  guard (bindEntry pilot q ∧ xs.size ≤ bound)
  let m ← parse raw
  guard (m = body t ∧ valid m)
  return beginAt m xs b

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem round_trip (t : Guest) : parse (binary (body t)) = some (body t) := by
  cases t <;> decide +kernel

theorem selected (t : Guest) (raw : Functional.Wasm.Bytes) :
    parse raw = some (body t) ↔ raw = binary (body t) := by
  refine ⟨fun ok => (parse_exact ok).2.symm,?_⟩
  rintro rfl
  exact round_trip t

theorem launch_iff (t raw q xs b) :
    launch t raw q xs b =
      if raw = binary (body t) ∧ q = expected ∧ xs.size ≤ bound
        then some (machine t xs b) else none := by
  simp only [launch,bound_iff]
  by_cases options : q = expected ∧ xs.size ≤ bound
  · by_cases eq : raw = binary (body t)
    · simp [options,guard,eq,round_trip,typed_tools,machine]
    have neq := mt (selected t raw).mp eq
    cases dec : parse raw with
    | none => simp [options,guard,eq]
    | some m =>
      rw [dec,Option.some.injEq] at neq
      simp [options,guard,eq,neq,failure]
  · simp [options,guard,failure]

def exposes (t raw q xs b n ys) :=
  ∃ v, launch t raw q xs b = some v ∧ observe (walk n v) = some ys

theorem exact_launch (t raw q xs b n ys) :
    exposes t raw q xs b n ys ↔
      raw = binary (body t) ∧ q = expected ∧ xs.size ≤ bound ∧
      fee t xs ≤ b ∧ finishTime t xs b ≤ n ∧ ys = spec t xs := by
  rw [exposes,launch_iff]
  split
  · rename_i ok
    constructor
    · rintro ⟨v,h,out⟩
      cases Option.some.inj h
      exact ⟨ok.1,ok.2.1,ok.2.2,(seen t ok.2.2 b n ys).mp out⟩
    · rintro ⟨_,_,small,rest⟩
      exact ⟨_,rfl,(seen t small b n ys).mpr rest⟩
  · rename_i bad
    constructor
    · rintro ⟨v,h,_⟩; contradiction
    · exact fun h => False.elim (bad ⟨h.1,h.2.1,h.2.2.1⟩)

end ExpressionWasm
