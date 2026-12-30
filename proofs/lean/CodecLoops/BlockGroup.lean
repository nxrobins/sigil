import CodecLoops.Triples
import CodecLoops.Trace

namespace Codec.Loops
open Air

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Triples

theorem group {xs : Array Byte} {ys r i cap b log} {x y z : Byte}
    (hx : xs.size ≤ 4096) (page : 1024+xs.size+cap ≤ 65536)
    (room : List.length ys+4 ≤ cap) (hi : i+3 ≤ xs.size) (bound : i%3 = 0)
    (h0 : xs[i]? = some x) (h1 : xs[i+1]? = some y) (h2 : xs[i+2]? = some z)
    (k : Keys r xs i ys.length cap) :
    ∃ r', advance .encode 2 (active 4 r xs ys cap (b+5) log) =
      active 4 r' xs (ys ++ three x y z) cap b (triple .block xs i ys.length x y z log) ∧
      Keys r' xs (i+3) (ys.length+4) cap := by
  obtain ⟨_,v0⟩ := Array.getElem_of_getElem? h0
  obtain ⟨_,v1⟩ := Array.getElem_of_getElem? h1
  obtain ⟨_,v2⟩ := Array.getElem_of_getElem? h2
  walk [k.index,k.bound,k.base,k.dst,k.offset,v0,v1,v2,offset,residue,triple,three_eq]
  all_goals try simp [Nat.add_assoc]
  all_goals constructor <;> simp [lookup,k.base,k.remain,k.len,k.dst,k.bound]

end Triples

end Codec.Loops
