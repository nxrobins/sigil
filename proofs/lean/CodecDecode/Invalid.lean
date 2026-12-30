import CodecDecode.Base

namespace Codec.Decoders
open Air Loops

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {xs : Array Byte} {ys : Bytes} {r : Regs} {i cap b c d : Nat} {log : History} {x : Byte}

theorem stopped (hx : xs.size ≤ 5464) (room : ys.length < cap)
    (k : SK r xs i ys.length c d) (read : xs[i]? = some x)
    (p : x = 61) (nz : c > 0) (small : c ≤ 64) :
    Ready .streamDecode xs cap b (active 1 r xs (1::ys) cap (b+1) log)
      (bad 3 1 7 ys (fetch i x (.debit::log))) := by
  subst x
  obtain ⟨hi,val⟩ := Array.getElem_of_getElem? read
  refine ⟨room,?_⟩
  dsimp only [bad,terminal]
  dw [k.pos,k.len,k.carry,k.base,k.err,val]

theorem wrongPad (hx : xs.size ≤ 5464) (room : ys.length < cap)
    (k : SK r xs i ys.length c d) (read : xs[i]? = some x)
    (p : x = 61) (zero : c = 0) (hd : d ≤ 64)
    (a : d ≠ 16) (e : d ≠ 4) (f : d ≠ 2) :
    Ready .streamDecode xs cap b (active 1 r xs (1::ys) cap (b+1) log)
      (bad 7 1 15 ys (fetch i x (.debit::log))) := by
  subst x c
  obtain ⟨hi,val⟩ := Array.getElem_of_getElem? read
  refine ⟨room,?_⟩
  dsimp only [bad,terminal]
  dw [k.pos,k.len,k.carry,k.scale,k.base,k.err,val]

theorem afterEnd (hx : xs.size ≤ 5464) (room : ys.length < cap)
    (k : SK r xs i ys.length c d) (read : xs[i]? = some x)
    (p : x ≠ 61) (hd : d = 0) :
    Ready .streamDecode xs cap b (active 1 r xs (1::ys) cap (b+1) log)
      (bad 3 1 16 ys (fetch i x (.debit::log))) := by
  subst d
  have ne := notPad p
  obtain ⟨hi,val⟩ := Array.getElem_of_getElem? read
  refine ⟨room,?_⟩
  dsimp only [bad,terminal]
  dw [k.pos,k.len,k.scale,k.base,k.err,val]

theorem afterPad (hx : xs.size ≤ 5464) (room : ys.length < cap)
    (k : SK r xs i ys.length c d) (read : xs[i]? = some x)
    (p : x ≠ 61) (hd : d = 2) :
    Ready .streamDecode xs cap b (active 1 r xs (1::ys) cap (b+1) log)
      (bad 5 1 19 ys (fetch i x (.debit::log))) := by
  subst d
  have ne := notPad p
  obtain ⟨hi,val⟩ := Array.getElem_of_getElem? read
  refine ⟨room,?_⟩
  dsimp only [bad,terminal]
  dw [k.pos,k.len,k.scale,k.base,k.err,val]

theorem invalidCode (hx : xs.size ≤ 5464) (room : ys.length < cap)
    (k : SK r xs i ys.length c d) (read : xs[i]? = some x)
    (p : x ≠ 61) (hd : d ≤ 64) (n : d ≠ 0) (n' : d ≠ 2) (v : index x = 64) :
    Ready .streamDecode xs cap b (active 1 r xs (1::ys) cap (b+2) log)
      (bad 7 2 22 ys (answer x (fetch i x (.debit::log)))) := by
  have ne := notPad p
  obtain ⟨hi,val⟩ := Array.getElem_of_getElem? read
  refine ⟨room,?_⟩
  dsimp only [bad,terminal]
  dw [k.pos,k.len,k.scale,k.base,k.err,val,v]


end Codec.Decoders
