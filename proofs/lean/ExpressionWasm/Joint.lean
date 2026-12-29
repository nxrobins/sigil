import ExpressionWasm.Evidence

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

open Expressions (Answer WellFormed bad invoke source recover render interpret compile)
open ExpressionTyped (Capture)
open BufferWasm (expected)

-- Each guest gets its own page, credit and step allowance. The raw
-- compiler guest is distinct from the closed module returned as data.
def delivers (u v xs a n b k text raw) :=
  exposes .interpreter u expected xs a n text ∧ exposes .compiler v expected xs b k raw

structure Together (p q : Capture) (u v : Functional.Wasm.Bytes) : Prop where
  interpreter : Evidence .interpreter p u
  compiler : Evidence .compiler q v
  different : u ≠ v
  typed : ExpressionTyped.Together p q
  threshold : ∀ xs a n b k text raw, delivers u v xs a n b k text raw ↔
    xs.size ≤ bound ∧
    fee .interpreter xs ≤ a ∧ finishTime .interpreter xs a ≤ n ∧
    fee .compiler xs ≤ b ∧ finishTime .compiler xs b ≤ k ∧
    text = interpret (bytes xs) ∧ raw = compile (bytes xs)
  agreement : ∀ xs a n b k text raw, delivers u v xs a n b k text raw →
    Answer (bytes xs) text ∧
      ((¬WellFormed (bytes xs) ∧ text = bad ∧ raw = bad ∧ invoke raw = none) ∨
       ∃ t, source t = bytes xs ∧ raw = Expressions.image (Expressions.code t) ∧
         invoke raw = some t.value ∧ render t.value = some text ∧
         recover raw = some (bytes xs) ∧ raw.length ≤ 12309 ∧ (Expressions.code t).length ≤ 8175)

theorem joint {p q u v} (left : check .interpreter p u = true)
    (right : check .compiler q v = true) : Together p q u v := by
  have typed := ExpressionTyped.joint ((check_iff ..).mp left).1 ((check_iff ..).mp right).1
  refine ⟨sound left,sound right,?_,typed,?_,?_⟩
  · rintro rfl
    have eq := (distinct left right).1
    contradiction
  · intro xs a n b k text raw
    simp only [delivers,exact_launch,(sound left).bytes,(sound right).bytes,
      true_and,spec]
    exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.1.2.2.1,h.2.2.1,h.2.2.2.1,h.1.2.2.2,h.2.2.2.2⟩,
      fun ⟨d,x,y,z,m,r,s⟩ => ⟨⟨d,x,y,r⟩,d,z,m,s⟩⟩
  intro xs a n b k text raw done
  obtain ⟨_,_,small,paid,_,rfl⟩ := (exact_launch ..).mp done.1
  obtain ⟨_,_,_,enough,_,rfl⟩ := (exact_launch ..).mp done.2
  apply typed.agreement xs small a (steps .interpreter xs) b (steps .compiler xs)
  exact (typed.both xs small ..).mpr ⟨paid,Nat.le_refl _,enough,Nat.le_refl _,rfl,rfl⟩

end ExpressionWasm
