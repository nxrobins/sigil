import ExpressionInterpreter.Sharp

namespace ExpressionInterpreter
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase start assign finish Legal Protected Exit word base)
open ExpressionCompiler (region region_append region_preserve region_write extract live
  finishWord value lt ge plus previous less equal collect collected_literal fromRight
  shr BadHead classify broken step_drop next_token no_fault denied_heap replayHeap)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

open BufferCore (Sections strip spent)

def cutoff (xs : Array UInt8) := clock .interpreter (fee (bytes xs))

structure Refines (observed : Sections) : Prop where
  matchesCode : Verified .interpreter observed
  exact : ∀ xs : Array UInt8, xs.size ≤ bound →
    Instance .interpreter xs (fee (bytes xs)) (cutoff xs)
  valid : ∀ (xs : Array UInt8) t, xs.size ≤ bound → source t = bytes xs →
    fee (bytes xs) = readerFee t ∧ fee (bytes xs) ≤ 77692
  budgets : ∀ xs : Array UInt8, xs.size ≤ bound →
    1 ≤ fee (bytes xs) ∧ fee (bytes xs) ≤ 77692 ∧ cutoff xs ≤ 699230
  malformed : ∀ xs : Array UInt8, xs.size ≤ bound → ¬WellFormed (bytes xs) →
    fee (bytes xs) ≤ 77654
  cuts : ∀ xs : Array UInt8, xs.size ≤ bound → ∀ b n i,
    let s := point reader (start xs b) n i
    s.phase ≠ .invalid ∧ s.phase ≠ .noSpace ∧ Legal xs b s.world ∧
    Protected xs b s.world ∧ s.world.heap = replayHeap xs s.world.log
  visible : ∀ xs : Array UInt8, xs.size ≤ bound → ∀ b raw,
    sends .interpreter xs b raw ↔ fee (bytes xs) ≤ b ∧ raw = interpret (bytes xs)
  denied : ∀ xs : Array UInt8, xs.size ≤ bound → ∀ b, b < fee (bytes xs) → ∀ k,
    let paid := trace .interpreter xs (fee (bytes xs)) (cutoff xs)
    let denied := trace .interpreter xs b (cutoff xs + k)
    let prior := strip (fee (bytes xs)-b) paid.world.log
    denied.phase = .refused ∧ denied.world.fuel = 0 ∧
      denied.world.log = .refused :: prior ∧ spent prior = b ∧
      denied.world.heap = replayHeap xs prior ∧ readBack denied = none

theorem checked {p} (ok : accepts .interpreter p = true) : Refines p := by
  refine ⟨sound ok,fun _ h => all_inputs h,?_,?_,?_,?_,fun _ h => (all_inputs h).visible,?_⟩
  · intro xs t h eq
    rw [←eq,valid_fee]
    have small : (source t).length ≤ bound := by simpa [eq,bytes] using h
    exact ⟨rfl,(maxima small).2.2.1⟩
  · intro xs h
    have a := bounded_fee (xs := bytes xs) (by simpa [bytes] using h)
    exact ⟨a.1,a.2.1,show 9 * fee (bytes xs) + 2 ≤ 699230 by omega⟩
  · intro xs h badInput
    have a := bounded_fee (xs := bytes xs) (by simpa [bytes] using h)
    apply a.2.2
    rw [interpret,evaluates,(malformed _).mpr badInput];rfl
  · intro xs h b n i
    have legal := all_cuts reader xs b n i
    have safe := no_fault (all_inputs h) b n i
    exact ⟨safe.1,safe.2,legal,BufferCore.protected_world h legal,ExpressionCompiler.recover_heap legal⟩
  · intro xs h b short k
    obtain ⟨ph,f,l⟩ := (all_inputs h).short b short k
    obtain ⟨m,n,out⟩ := denied_heap (all_inputs h) short k
    exact ⟨ph,f,l,n,m,out⟩

theorem unique_fee {xs : Array UInt8} (small : xs.size ≤ bound) {b n}
    (other : Instance .interpreter xs b n) : b = fee (bytes xs) := by
  have result := all_inputs small
  exact Nat.le_antisymm
    ((other.visible _ _).mp ((result.visible _ _).mpr ⟨Nat.le_refl _,rfl⟩)).1
    ((result.visible _ _).mp ((other.visible _ _).mpr ⟨Nat.le_refl _,rfl⟩)).1

end ExpressionInterpreter
