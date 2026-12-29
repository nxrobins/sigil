import CodecLoops.Steps

namespace Codec.Loops
open Air

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Triples

structure Keys (r : Regs) (xs : Array Byte) (i j cap : Nat) : Prop where
  base : r 0 = some 1024
  remain : r 4 = some (xs.size%3)
  len : r 7 = some cap
  dst : r 12 = some (delta xs)
  index : r 13 = some i
  offset : r 14 = some j
  bound : r 15 = some (xs.size/3*3)

theorem start (xs : Array Byte) (b : Nat) (hx : xs.size ≤ 4096) :
    let n := (xs.size+2)/3*4
    ∃ r, advance .encode 3 (begin xs b) =
       active 4 r xs [] n b [.alloc (delta xs) n] ∧ Keys r xs 0 0 n := by
  dsimp only
  by_cases q : xs.size - xs.size/3*3 = 0
  · have full : (xs.size+2)/3*4 = xs.size/3*4 := by omega
    walk [full]
    constructor <;> simp [lookup,delta] <;> omega
  · have full : (xs.size+2)/3*4 = xs.size/3*4+4 := by omega
    walk [full]
    constructor <;> simp [lookup,delta] <;> omega

end Triples

end Codec.Loops
