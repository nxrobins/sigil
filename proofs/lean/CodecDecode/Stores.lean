import CodecDecode.Groups

namespace Codec.Decoders
open Air Loops

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {xs : Array Byte} {ys : Bytes} {r : Regs} {i cap m : Nat} {log : History}

theorem store1 (hx : xs.size ≤ 5464) (pos : i+4 ≤ xs.size)
    (room : ys.length+1 < cap) (page : 1024+xs.size+cap ≤ 65536)
    (small : m < 16777216) (k : Word r xs i ys.length m 1) :
    Travel xs cap 32 r ys log 5 0 4 (ys++[hi m])
      (emit xs (ys.length+1) (hi m) log)
      (fun u => BK u xs (i+4) (ys.length+1)) := by
  intro b
  dw [k.dst,k.off,k.use,k.pos,k.fst,hi]
  try simp [Nat.add_assoc]
  constructor <;> simp [lookup,k.len,k.base,k.dst,k.err]

theorem store2 (hx : xs.size ≤ 5464) (pos : i+4 ≤ xs.size)
    (room : ys.length+2 < cap) (page : 1024+xs.size+cap ≤ 65536)
    (small : m < 16777216) (k : Word r xs i ys.length m 2) :
    Travel xs cap 32 r ys log 5 0 4 (ys++[hi m,mid m])
      (emit xs (ys.length+2) (mid m) (emit xs (ys.length+1) (hi m) log))
      (fun u => BK u xs (i+4) (ys.length+2)) := by
  intro b
  dw [k.dst,k.off,k.use,k.pos,k.fst,k.pair,hi,mid]
  try simp [Nat.add_assoc]
  constructor <;> simp [lookup,k.len,k.base,k.dst,k.err]

theorem store3 (hx : xs.size ≤ 5464) (pos : i+4 ≤ xs.size)
    (room : ys.length+3 < cap) (page : 1024+xs.size+cap ≤ 65536)
    (small : m < 16777216) (k : Word r xs i ys.length m 3) :
    Travel xs cap 32 r ys log 5 0 4 (ys++[hi m,mid m,lo m])
      (emit xs (ys.length+3) (lo m) (emit xs (ys.length+2) (mid m) (emit xs (ys.length+1) (hi m) log)))
      (fun u => BK u xs (i+4) (ys.length+3)) := by
  intro b
  dw [k.dst,k.off,k.use,k.pos,k.fst,k.pair,k.word,hi,mid,lo]
  try simp [Nat.add_assoc]
  constructor <;> simp [lookup,k.len,k.base,k.dst,k.err]

end Codec.Decoders
