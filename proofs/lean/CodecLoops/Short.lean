import CodecLoops.Outcome

namespace Codec.Loops
open Air

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

-- Exhaustion blocks exposure even if the last byte was already written.
def writtenShort (n : Nat) := n/3*4+n%3

theorem written (t : Kind) (xs : Array Byte) (i j : Nat) (l : History) (ys : Bytes) :
    ((strip 1 (events t xs i j l ys)).filterMap output).length =
      (l.filterMap output).length + writtenShort ys.length := by
  match ys with
  | [] | [a] | [a,b] =>
    cases t <;> simp [events,lone,pair,send,pad,fetch,strip,output,writtenShort]
  | a::b::c::tail =>
    rw [events,written t xs (i+3) (j+4) _ tail]
    cases t <;> simp [triple,send,fetch,output,writtenShort] <;> omega

theorem one_short (t : Kind) (xs : Array Byte) (legal : xs.size ≤ 4096) :
    let z := final t xs (cost t xs.size - 1)
    let data := (format xs.toList).take (writtenShort xs.size)
    z.phase = .exhausted ∧ readResult z = none ∧
      z.world.output = some (filled data (capacity xs)) := by
  let z := final t xs (cost t xs.size - 1)
  have pos := (bounds t legal).2.2.1
  have h := exhausted t legal (b := cost t xs.size-1) (by omega)
  obtain ⟨front,⟨tail,eq⟩,_,writes,buf⟩ := h.buffer
  refine ⟨h.stopped,h.hidden,?_⟩
  have len : (z.world.log.filterMap output).length = writtenShort xs.size := by
    unfold z
    rw [h.trace,show cost t xs.size-(cost t xs.size-1) = 1 by omega]
    simp [history,strip,output,written]
  unfold z at len
  rw [writes,List.length_reverse,cellLen] at len
  rw [buf,eq,←len,List.take_left]

theorem complete_but_hidden (t : Kind) (xs : Array Byte)
    (legal : xs.size ≤ 4096) (whole : xs.size%3 = 0) :
    let z := final t xs (cost t xs.size - 1)
    z.phase = .exhausted ∧ readResult z = none ∧
      z.world.output = (final t xs (cost t xs.size)).world.output := by
  have h := one_short t xs legal
  have full := (funded t legal (Nat.le_refl _)).2.2.2
  have len : (format xs.toList).length ≤ writtenShort xs.size := by
    simp [Codec.length,writtenShort]
    omega
  refine ⟨h.1,h.2.1,?_⟩
  rw [h.2.2,List.take_of_length_le len]
  exact (congrArg Store.output full).symm

end Codec.Loops
