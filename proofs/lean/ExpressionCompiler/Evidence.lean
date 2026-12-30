import ExpressionCompiler.Cuts
import ExpressionCompiler.Sharp
import Expressions.Pair

namespace ExpressionCompiler
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase start assign finish Legal Protected Exit word base)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

open BufferCore (Sections strip spent)

def cutoff (xs : Array UInt8) := clock .compiler (fee (bytes xs))

-- All-input compiler theorem at the checked AIR endpoint. The eval
-- judgment is about the returned module, in the restricted target model.
structure Refines (observed : Sections) : Prop where
  matchesCode : Verified .compiler observed
  exact : ∀ xs : Array UInt8, xs.size ≤ bound →
    Instance .compiler xs (fee (bytes xs)) (cutoff xs)
  valid : ∀ (xs : Array UInt8) t, xs.size ≤ bound → source t = bytes xs →
    fee (bytes xs) = writerFee t ∧ fee (bytes xs) ≤ 8596
  budgets : ∀ xs : Array UInt8, xs.size ≤ bound →
    1 ≤ fee (bytes xs) ∧ fee (bytes xs) ≤ 9102 ∧ cutoff xs ≤ 100124
  cuts : ∀ xs : Array UInt8, xs.size ≤ bound → ∀ b n i,
    let s := point writer (start xs b) n i
    s.phase ≠ .invalid ∧ s.phase ≠ .noSpace ∧ Legal xs b s.world ∧
    Protected xs b s.world ∧ s.world.heap = replayHeap xs s.world.log
  visible : ∀ xs : Array UInt8, xs.size ≤ bound → ∀ b raw,
    sends .compiler xs b raw ↔ fee (bytes xs) ≤ b ∧ raw = compile (bytes xs)
  denied : ∀ xs : Array UInt8, xs.size ≤ bound → ∀ b, b < fee (bytes xs) → ∀ k,
    let paid := trace .compiler xs (fee (bytes xs)) (cutoff xs)
    let denied := trace .compiler xs b (cutoff xs + k)
    let prior := strip (fee (bytes xs)-b) paid.world.log
    denied.phase = .refused ∧ denied.world.fuel = 0 ∧
      denied.world.log = .refused :: prior ∧ spent prior = b ∧
      denied.world.heap = replayHeap xs prior ∧ readBack denied = none
  result : ∀ xs : Array UInt8, xs.size ≤ bound → ∀ b raw,
    sends .compiler xs b raw →
    (¬WellFormed (bytes xs) ∧ raw = bad ∧ invoke raw = none ∧ interpret (bytes xs) = bad) ∨
    ∃ t, source t = bytes xs ∧ raw = image (code t) ∧
      validatesPair (bytes xs) raw = true ∧ recover raw = some (bytes xs) ∧
      invoke raw = some t.value ∧ render t.value = some (interpret (bytes xs)) ∧
      raw.length ≤ 12309 ∧ (code t).length ≤ 8175

theorem checked {p} (ok : accepts .compiler p = true) : Refines p := by
  refine ⟨sound ok,fun _ h => all_inputs h,?_,?_,?_,fun _ h => (all_inputs h).visible,?_,?_⟩
  · intro xs t h eq
    rw [←eq,valid_fee]
    have small : (source t).length ≤ bound := by simpa [eq,bytes] using h
    exact ⟨rfl,(maxima small).2.2.2⟩
  · intro xs h
    have a := limit (xs := bytes xs) (by simpa [bytes] using h)
    exact ⟨a.1,a.2,show 11 * fee (bytes xs) + 2 ≤ 100124 by omega⟩
  · intro xs h b n i
    have legal := all_cuts writer xs b n i
    have safe := no_fault (all_inputs h) b n i
    exact ⟨safe.1,safe.2,legal,BufferCore.protected_world h legal,recover_heap legal⟩
  · intro xs h b short k
    obtain ⟨ph,f,l⟩ := (all_inputs h).short b short k
    obtain ⟨m,n,out⟩ := denied_heap (all_inputs h) short k
    exact ⟨ph,f,l,n,m,out⟩
  intro xs h b raw out
  obtain ⟨_,rfl⟩ := ((all_inputs h).visible b raw).mp out
  have small : (bytes xs).length ≤ bound := by simpa [bytes] using h
  rcases total small with ⟨neg,i,c,f⟩|⟨t,src,i,c,v,run,len,ops,_⟩
  · exact .inl ⟨neg,c,f,i⟩
  exact .inr ⟨t,src,c,v,(certificate v).1,run,(rendered _).trans (congrArg some i.symm),len,ops⟩

theorem unique_fee {xs : Array UInt8} (small : xs.size ≤ bound) {b n}
    (other : Instance .compiler xs b n) : b = fee (bytes xs) := by
  have result := all_inputs small
  exact Nat.le_antisymm
    ((other.visible _ _).mp ((result.visible _ _).mpr ⟨Nat.le_refl _,rfl⟩)).1
    ((result.visible _ _).mp ((other.visible _ _).mpr ⟨Nat.le_refl _,rfl⟩)).1

end ExpressionCompiler
