import ExpressionTyped.Safety

namespace ExpressionTyped
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase put finish Legal Protected Exit word base
  invalid assign Bin Sections)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

open ExpressionCompiler (terminal_choice denied_heap no_fault replayHeap recover_heap)
open BufferCore (reduced strip spent Coupled)

structure Capture where
  typed : List Nat
  desugared : List Nat
  stages : Sections

def acceptsAll (g : Guest) (c : Capture) : Bool :=
  decide (c.typed = encode (program g) ∧ c.desugared = c.typed) &&
    accepts g c.stages

theorem unchanged {g a} (ok : acceptsAll g a = true) {b} (diff : a ≠ b) :
    acceptsAll g b = false := by
  by_cases same : a.stages = b.stages
  · cases h : acceptsAll g b with
    | false => rfl
    | true =>
      obtain ⟨x,y⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
      obtain ⟨u,v⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
      cases a;cases b; simp_all
  simp [acceptsAll,invalidate (Bool.and_eq_true_iff.mp ok).2 same]

structure Refines (g : Guest) (c : Capture) : Prop where
  exactT : c.typed = encode (program g)
  exactD : c.desugared = c.typed
  scopeOK : wellFormed (program g) = true
  air : Verified g c.stages
  lower : Bridge g (layout g)
  invalidate : ∀ d, c ≠ d → acceptsAll g d = false
  allCuts : ∀ xs : Array UInt8, xs.size ≤ bound → ∀ b k i, Safe g xs b k i
  returns : ∀ xs : Array UInt8, xs.size ≤ bound → ∀ b k n w,
    Direct.checkedAt g xs b k n w ↔ fee g xs ≤ b ∧ steps g xs ≤ k ∧
      (settled g xs).phase = .done n ∧ balance (settled g xs).world (b-fee g xs) = w
  result : ∀ xs : Array UInt8, xs.size ≤ bound → ∀ b k ys,
    displays g xs b k ys ↔ fee g xs ≤ b ∧ steps g xs ≤ k ∧ ys = spec g xs
  time : ∀ xs : Array UInt8, xs.size ≤ bound → ∀ b k,
    Ended (execute g xs b k).state ↔ duration g xs b ≤ k
  clocks : ∀ xs : Array UInt8, xs.size ≤ bound → ∀ b,
    duration g xs b ≤ steps g xs ∧ steps g xs ≤ cap g xs ∧
      (fee g xs ≤ b → duration g xs b = steps g xs)
  refused : ∀ xs : Array UInt8, xs.size ≤ bound → ∀ b k,
    (execute g xs b k).state.phase = .refused ↔ b < fee g xs ∧ duration g xs b ≤ k
  denied : ∀ xs : Array UInt8, xs.size ≤ bound → ∀ b k, b < fee g xs → duration g xs b ≤ k →
    let s := (execute g xs b k).state
    let prior := strip (fee g xs-b) (settled g xs).world.log
    s.phase = .refused ∧ s.world.fuel = 0 ∧ s.world.log = .refused :: prior ∧
      spent prior = b ∧ s.world.heap = replayHeap xs prior ∧ readBack s = none

theorem verified {g c} (ok : acceptsAll g c = true) : Refines g c := by
  obtain ⟨code,air⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨a,b⟩ := of_decide_eq_true code
  refine ⟨a,b,scope g,sound air,connected g,fun _ => unchanged ok,fun _ => safe g,
    fun _ => lexical g,fun _ => display g,fun _ => ended_iff g,?_,fun _ => refused_iff g,
    fun _ h _ _ => retained g h⟩
  intro xs h budget
  refine ⟨?_,(limit g h _ _).mp (stabilized g h _),funded_time g h⟩
  rcases Nat.le_total budget (fee g xs) with short|enough
  · exact faster g h short
  exact Nat.le_of_eq (funded_time g h enough)

def delivered (xs : Array UInt8) (a n b k : Nat) (text raw : Bytes) :=
  displays .interpreter xs a n text ∧ displays .compiler xs b k raw

structure Together (p q : Capture) : Prop where
  interpreter : Refines .interpreter p
  compiler : Refines .compiler q
  pair : ExpressionInterpreter.Together p.stages q.stages
  both : ∀ xs : Array UInt8, xs.size ≤ bound → ∀ a n b k text raw,
    delivered xs a n b k text raw ↔
      fee .interpreter xs ≤ a ∧ steps .interpreter xs ≤ n ∧
      fee .compiler xs ≤ b ∧ steps .compiler xs ≤ k ∧
      text = interpret (bytes xs) ∧ raw = compile (bytes xs)
  agreement : ∀ xs : Array UInt8, xs.size ≤ bound → ∀ a n b k text raw,
    delivered xs a n b k text raw →
      Answer (bytes xs) text ∧
      ((¬WellFormed (bytes xs) ∧ text = bad ∧ raw = bad ∧ invoke raw = none) ∨
       ∃ t, source t = bytes xs ∧ raw = image (code t) ∧
         invoke raw = some t.value ∧ render t.value = some text ∧
         recover raw = some (bytes xs) ∧ raw.length ≤ 12309 ∧ (code t).length ≤ 8175)

theorem joint {p q} (left : acceptsAll .interpreter p = true)
    (right : acceptsAll .compiler q = true) : Together p q := by
  have pair := ExpressionInterpreter.joint (Bool.and_eq_true_iff.mp left).2
    (Bool.and_eq_true_iff.mp right).2
  refine ⟨verified left,verified right,pair,?_,?_⟩
  · intro xs h a n b k text raw
    rw [delivered,display _ h,display _ h]
    constructor
    · rintro ⟨⟨a,n,t⟩,b,k,r⟩
      exact ⟨a,n,b,k,t,r⟩
    rintro ⟨a,n,b,k,t,r⟩
    exact ⟨⟨a,n,t⟩,b,k,r⟩
  intro xs h a n b k text raw done
  apply (pair.both xs h).agreement a b text raw
  exact ⟨⟨n,(delivers _ h ..).mpr ((display _ h ..).mp done.1)⟩,
    ⟨k,(delivers _ h ..).mpr ((display _ h ..).mp done.2)⟩⟩

end ExpressionTyped
