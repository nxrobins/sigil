import CodecLoops.Streaming
import CodecLoops.Return

namespace Codec.Loops
open Air

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Streaming

theorem stop {xs : Array Byte} {ys r cap b log}
    (page : 1024+xs.size+cap ≤ 65536) (exactSize : cap = List.length ys)
    (k : Keys r xs xs.size ys.length 0 4) :
    pending .streamEncode xs ys cap b (.debit :: log)
      (advance .streamEncode 3 (active 1 r xs ys cap (b+1) log)) := by
  subst cap
  walk [pending,k.index,k.len,k.dst,k.offset,k.divisor]

theorem padTwo {xs : Array Byte} {ys r cap b log c}
    (page : 1024+xs.size+cap ≤ 65536) (exactSize : cap = List.length ys+3)
    (k : Keys r xs xs.size ys.length c 16) (hc : c ≤ 48) :
    pending .streamEncode xs (ys ++ [digit c,61,61]) cap b
      (pad xs (ys.length+2) (pad xs (ys.length+1) (send xs ys.length c (.debit :: log))))
      (advance .streamEncode 4 (active 1 r xs ys cap (b+2) log)) := by
  subst cap
  walk [pending,k.index,k.len,k.dst,k.offset,k.divisor,k.carry,offset]
  all_goals simp [lookup,k.dst,delta,Nat.add_assoc]

theorem padOne {xs : Array Byte} {ys r cap b log c}
    (page : 1024+xs.size+cap ≤ 65536) (exactSize : cap = List.length ys+2)
    (k : Keys r xs xs.size ys.length c 64) (hc : c ≤ 60) :
    pending .streamEncode xs (ys ++ [digit c,61]) cap b
      (pad xs (ys.length+1) (send xs ys.length c (.debit :: log)))
      (advance .streamEncode 4 (active 1 r xs ys cap (b+2) log)) := by
  subst cap
  walk [pending,k.index,k.len,k.dst,k.offset,k.divisor,k.carry,offset]
  all_goals simp [lookup,k.dst,delta,Nat.add_assoc]

end Streaming

end Codec.Loops
