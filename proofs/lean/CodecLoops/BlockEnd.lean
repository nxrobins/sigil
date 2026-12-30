import CodecLoops.BlockGroup
import CodecLoops.Return

namespace Codec.Loops
open Air

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Triples

theorem stop {xs : Array Byte} {ys r cap b log}
    (page : 1024+xs.size+cap ≤ 65536) (bound : xs.size%3 = 0)
    (k : Keys r xs xs.size (List.length ys) cap) :
    pending .encode xs ys cap b (.debit :: log)
      (advance .encode 4 (active 4 r xs ys cap (b+1) log)) := by
  walk [pending,k.index,k.bound,k.remain,k.len,k.dst,bound]

theorem single {xs : Array Byte} {ys r i cap b log} {x : Byte}
    (page : 1024+xs.size+cap ≤ 65536) (room : List.length ys+4 ≤ cap)
    (hi : i+1 = xs.size) (bound : i%3 = 0) (h : xs[i]? = some x)
    (k : Keys r xs i ys.length cap) :
    pending .encode xs (ys ++ one x) cap b (lone .block xs i ys.length x log)
      (advance .encode 3 (active 4 r xs ys cap (b+3) log)) := by
  obtain ⟨_,v⟩ := Array.getElem_of_getElem? h
  walk [pending,k.index,k.bound,k.remain,k.base,k.dst,k.len,k.offset,v,offset,residue,lone,one_eq]
  all_goals simp [Nat.add_assoc,lookup,k.dst,k.len,delta]

theorem double {xs : Array Byte} {ys r i cap b log} {x y : Byte}
    (page : 1024+xs.size+cap ≤ 65536) (room : List.length ys+4 ≤ cap)
    (hi : i+2 = xs.size) (bound : i%3 = 0)
    (h0 : xs[i]? = some x) (h1 : xs[i+1]? = some y)
    (k : Keys r xs i ys.length cap) :
    pending .encode xs (ys ++ two x y) cap b (pair .block xs i ys.length x y log)
      (advance .encode 4 (active 4 r xs ys cap (b+4) log)) := by
  obtain ⟨_,v0⟩ := Array.getElem_of_getElem? h0
  obtain ⟨_,v1⟩ := Array.getElem_of_getElem? h1
  walk [pending,k.index,k.bound,k.remain,k.base,k.dst,k.len,k.offset,v0,v1,offset,residue,pair,two_eq]
  all_goals simp [Nat.add_assoc,lookup,k.dst,k.len,delta]

end Triples

end Codec.Loops
