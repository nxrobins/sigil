import ExpressionInterpreter.Evidence

namespace ExpressionInterpreter
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase start assign finish Legal Protected Exit word base)
open ExpressionCompiler (region region_append region_preserve region_write extract live
  finishWord value lt ge plus previous less equal collect collected_literal fromRight
  shr BadHead classify broken step_drop next_token no_fault denied_heap replayHeap)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

open BufferCore (Sections)

def row (xs : Array UInt8) : Trial :=
  ⟨xs,fee (bytes xs),cutoff xs,ExpressionCompiler.fee (bytes xs),ExpressionCompiler.cutoff xs⟩

structure Together (p q : Sections) : Prop where
  interpreter : Refines p
  compiler : ExpressionCompiler.Refines q
  both : ∀ xs : Array UInt8, xs.size ≤ bound → Pair p q (row xs)

theorem joint {p q} (left : accepts .interpreter p = true)
    (right : accepts .compiler q = true) : Together p q := by
  refine ⟨checked left,ExpressionCompiler.checked right,?_⟩
  intro xs domain
  let r := row xs
  have x : Instance .interpreter r.xs r.a r.n := all_inputs domain
  have y : Instance .compiler r.xs r.b r.k := ExpressionCompiler.all_inputs domain
  have joint (a b text raw) : delivered r a b text raw ↔
      r.a ≤ a ∧ r.b ≤ b ∧ text = interpret (bytes r.xs) ∧ raw = compile (bytes r.xs) := by
    unfold delivered sends
    rw [x.visible,y.visible]
    exact ⟨fun h => ⟨h.1.1,h.2.1,h.1.2,h.2.2⟩, fun h => ⟨⟨h.1,h.2.2.1⟩,h.2.1,h.2.2.2⟩⟩
  refine ⟨sound left,sound right,x,y,joint,?_⟩
  intro a b text raw done
  obtain ⟨_,_,rfl,rfl⟩ := (joint ..).mp done
  refine ⟨(interprets ..).mp rfl,?_⟩
  have h : (bytes r.xs).length ≤ bound := by simpa [bytes] using x.inDomain
  rcases total h with bad|⟨t,src,lineEq,e,_,run,small,n,_⟩
  · exact .inl bad
  have limit : (source t).length ≤ bound := by rw [src]; exact h
  exact .inr ⟨t,src,e,run,(rendered _).trans (congrArg some lineEq.symm),
    by rw [e,recover_source limit,src],small,n⟩

end ExpressionInterpreter
