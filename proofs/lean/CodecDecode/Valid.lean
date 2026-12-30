import CodecDecode.Base

namespace Codec.Decoders
open Air Loops

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {xs : Array Byte} {ys : Bytes} {r : Regs} {i cap b c d : Nat} {log : History} {x : Byte}

theorem pad16 (hx : xs.size ≤ 5464) (read : xs[i]? = some (61 : Byte))
    (k : SK r xs i ys.length 0 16) :
    ∃ u, advance .streamDecode 7 (active 1 r xs (1::ys) cap (b+1) log) =
      active 1 u xs (1::ys) cap b (fetch i 61 (.debit::log)) ∧ SK u xs (i+1) ys.length 0 2 := by
  obtain ⟨hi,val⟩ := Array.getElem_of_getElem? read
  dw [k.pos,k.len,k.carry,k.scale,k.base,val]
  constructor <;> simp [lookup,k.base,k.len,k.dst,k.err,k.off,k.carry]

theorem pad4 (hx : xs.size ≤ 5464) (read : xs[i]? = some (61 : Byte))
    (k : SK r xs i ys.length 0 4) :
    ∃ u, advance .streamDecode 8 (active 1 r xs (1::ys) cap (b+1) log) =
      active 1 u xs (1::ys) cap b (fetch i 61 (.debit::log)) ∧ SK u xs (i+1) ys.length 0 0 := by
  obtain ⟨hi,val⟩ := Array.getElem_of_getElem? read
  dw [k.pos,k.len,k.carry,k.scale,k.base,val]
  constructor <;> simp [lookup,k.base,k.len,k.dst,k.err,k.off,k.carry]

theorem pad2 (hx : xs.size ≤ 5464) (read : xs[i]? = some (61 : Byte))
    (k : SK r xs i ys.length 0 2) :
    ∃ u, advance .streamDecode 9 (active 1 r xs (1::ys) cap (b+1) log) =
      active 1 u xs (1::ys) cap b (fetch i 61 (.debit::log)) ∧ SK u xs (i+1) ys.length 0 0 := by
  obtain ⟨hi,val⟩ := Array.getElem_of_getElem? read
  dw [k.pos,k.len,k.carry,k.scale,k.base,val]
  constructor <;> simp [lookup,k.base,k.len,k.dst,k.err,k.off,k.carry]

theorem initial (hx : xs.size ≤ 5464) (read : xs[i]? = some x)
    (k : SK r xs i ys.length 0 1) (ok : index x ≠ 64) :
    ∃ u, advance .streamDecode 11 (active 1 r xs (1::ys) cap (b+2) log) =
      active 1 u xs (1::ys) cap b (answer x (fetch i x (.debit::log))) ∧
      SK u xs (i+1) ys.length (index x) 64 := by
  have ne := notPad (real_symbol ok)
  have lt := (symbol ok).1
  obtain ⟨hi,val⟩ := Array.getElem_of_getElem? read
  dw [k.pos,k.len,k.carry,k.scale,k.base,val]
  constructor <;> simp [lookup,k.base,k.len,k.dst,k.err,k.off]

theorem octet (hx : xs.size ≤ 5464) (read : xs[i]? = some x)
    (room : ys.length+1 < cap) (page : 1024+xs.size+cap ≤ 65536)
    (k : SK r xs i ys.length c d) (ok : index x ≠ 64)
    (small : c < d) (scale : d = 64 ∨ d = 16 ∨ d = 4) :
    let n := c*64+index x
    let q := d/4
    let a := Fin.ofNat 256 (n/q)
    ∃ u, advance .streamDecode 11 (active 1 r xs (1::ys) cap (b+2) log) =
      active 1 u xs (1::(ys++[a])) cap b
        (emit xs (ys.length+1) a (answer x (fetch i x (.debit::log)))) ∧
      SK u xs (i+1) (ys.length+1) (n-n/q*q) q := by
  have ne := notPad (real_symbol ok)
  have lt := (symbol ok).1
  obtain ⟨hi,val⟩ := Array.getElem_of_getElem? read
  rcases scale with rfl|rfl|rfl
  all_goals
    dsimp only
    dw [k.pos,k.len,k.carry,k.scale,k.base,k.off,k.dst,val]
    constructor <;> simp [lookup,k.base,k.len,k.dst,k.err]

end Codec.Decoders
