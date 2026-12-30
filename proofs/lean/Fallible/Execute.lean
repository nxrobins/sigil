import Fallible.Entry

namespace Fallible

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem pack_result (v a b tail k) :
    packed (a::b::tail) ((terminal v k).prepend (enter a.val b.val ++ work k)) =
    if emitOn v k then scaled (1024 + (a::b::tail).length + size (work k)) 4294967296 + 1
    else scaled 1024 4294967296 := by
  cases h : emitOn v k <;> simp [packed,Plan.prepend,terminal,h,enter,size,width]

theorem execute (v xs) :
    run (tests v) xs = some (encodeAnswer xs (predict v xs)) := by
  match xs with
  | [] | [_] =>
    simp only [predict,encodeAnswer,packed,List.isEmpty,if_true]
    rfl
  | a::b::tail =>
    let p := 1024 + (a::b::tail).length
    rw [start_pair,actual_pair _ a b tail p]
    simp only [predict,answerCall]
    have long := has_digits a b tail
    rw [dispatch_rule _ _ _ _ _ _ _ long]
    rw [encodeAnswer,pack_result]
    simp only [prepend,Option.map_some,enter,Plan.prepend,
      List.cons_append,List.nil_append]

theorem aligned (xs) : predict .aligned xs = typedRun xs := by
  match xs with
  | [] | [_] => rfl
  | a::b::tail =>
    simp only [predict,typedRun,lexical_pair a b tail]
    have long := has_digits a b tail
    generalize classify (a::b::tail) = k at *
    cases k <;> first | contradiction | rfl

theorem preserved (xs) :
    run shadow xs = some (encodeAnswer xs (typedRun xs)) := by
  rw [← aligned]
  exact execute .aligned xs


end Fallible
