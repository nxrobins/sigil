import CodecLoops.StreamEnd
import CodecLoops.Trace

namespace Codec.Loops
open Air

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Streaming

theorem first {xs : Array Byte} {ys r i cap b log} {x : Byte}
    (hx : xs.size ≤ 4096) (page : 1024+xs.size+cap ≤ 65536)
    (room : List.length ys < cap) (h : xs[i]? = some x) (hi : i < xs.size)
    (k : Keys r xs i ys.length 0 4) :
    ∃ r', advance .streamEncode 4 (active 1 r xs ys cap (b+2) log) =
      active 1 r' xs (ys ++ [digit (x.val/4)]) cap b
        (send xs ys.length (x.val/4) (fetch i x (.debit :: log))) ∧
      Keys r' xs (i+1) (ys.length+1) (x.val%4*16) 16 := by
  simpa only [Nat.zero_add,residue] using
    partialGroup (b := b) (log := log) hx page room h hi k (.inl ⟨rfl,rfl⟩)

theorem firstTwo {xs : Array Byte} {ys r i cap b log} {x y : Byte}
    (hx : xs.size ≤ 4096) (page : 1024+xs.size+cap ≤ 65536)
    (room : List.length ys+2 ≤ cap) (hi : i+2 ≤ xs.size)
    (h0 : xs[i]? = some x) (h1 : xs[i+1]? = some y)
    (k : Keys r xs i ys.length 0 4) :
    let a := x.val/4
    let d := x.val%4*16+y.val/16
    ∃ r', advance .streamEncode 8 (active 1 r xs ys cap (b+4) log) =
      active 1 r' xs (ys ++ [digit a,digit d]) cap b
        (send xs (ys.length+1) d (fetch (i+1) y
          (.debit :: send xs ys.length a (fetch i x (.debit :: log))))) ∧
      Keys r' xs (i+2) (ys.length+2) (y.val%16*4) 64 := by
  obtain ⟨r₁,e₁,k₁⟩ := first (b := b+2) (log := log) (ys := ys) hx page
    (by omega) h0 (by omega) k
  rw [show 8 = 4+4 by rfl, combine, e₁]
  let p := ys ++ [digit (x.val/4)]
  have len : p.length = ys.length+1 := by simp [p]
  rw [←len] at k₁
  have h := partialGroup (b := b) (ys := p)
    (log := send xs ys.length (x.val/4) (fetch i x (.debit :: log)))
    hx page (by omega) h1 (by omega) k₁ (.inr ⟨rfl,by omega⟩)
  simpa [p,residue] using h

theorem group {xs : Array Byte} {ys r i cap b log} {x y z : Byte}
    (hx : xs.size ≤ 4096) (page : 1024+xs.size+cap ≤ 65536)
    (room : List.length ys+4 ≤ cap) (hi : i+3 ≤ xs.size)
    (h0 : xs[i]? = some x) (h1 : xs[i+1]? = some y) (h2 : xs[i+2]? = some z)
    (k : Keys r xs i ys.length 0 4) :
    ∃ r', advance .streamEncode 12 (active 1 r xs ys cap (b+7) log) =
      active 1 r' xs (ys ++ three x y z) cap b (triple .stream xs i ys.length x y z log) ∧
      Keys r' xs (i+3) (ys.length+4) 0 4 := by
  obtain ⟨r₁,e₁,k₁⟩ := firstTwo (b := b+3) (log := log) (ys := ys) hx page
    (by omega) (by omega) h0 h1 k
  rw [show 12 = 8+4 by rfl, combine, e₁]
  let a := x.val/4
  let d := x.val%4*16+y.val/16
  let p := ys ++ [digit a,digit d]
  have len : p.length = ys.length+2 := by simp [p]
  rw [←len] at k₁
  have h := fullGroup (b := b) (ys := p)
    (log := send xs (ys.length+1) d (fetch (i+1) y
      (.debit :: send xs ys.length a (fetch i x (.debit :: log)))))
    hx page (by omega) h2 (by omega) k₁ (by omega)
  simpa [p,a,d,residue,three_eq,triple] using h

theorem single {xs : Array Byte} {ys r i cap b log} {x : Byte}
    (hx : xs.size ≤ 4096) (page : 1024+xs.size+cap ≤ 65536)
    (room : List.length ys+4 = cap)
    (hi : i+1 = xs.size) (h : xs[i]? = some x)
    (k : Keys r xs i ys.length 0 4) :
    pending .streamEncode xs (ys ++ one x) cap b (lone .stream xs i ys.length x log)
      (advance .streamEncode 8 (active 1 r xs ys cap (b+4) log)) := by
  obtain ⟨r₁,e₁,k₁⟩ := first (b := b+2) (log := log) (ys := ys)
    hx page (by omega) h (by omega) k
  rw [show 8 = 4+4 by rfl, combine, e₁]
  let p := ys ++ [digit (x.val/4)]
  have len : p.length = ys.length+1 := by simp [p]
  rw [←len,hi] at k₁
  have done := padTwo (b := b) (ys := p)
    (log := send xs ys.length (x.val/4) (fetch i x (.debit :: log)))
    page (by omega) k₁ (by omega)
  simpa [p,one_eq,lone] using done

theorem double {xs : Array Byte} {ys r i cap b log} {x y : Byte}
    (hx : xs.size ≤ 4096) (page : 1024+xs.size+cap ≤ 65536)
    (room : List.length ys+4 = cap)
    (hi : i+2 = xs.size) (h0 : xs[i]? = some x) (h1 : xs[i+1]? = some y)
    (k : Keys r xs i ys.length 0 4) :
    pending .streamEncode xs (ys ++ two x y) cap b (pair .stream xs i ys.length x y log)
      (advance .streamEncode 12 (active 1 r xs ys cap (b+6) log)) := by
  obtain ⟨r₁,e₁,k₁⟩ := firstTwo (b := b+2) (log := log) (ys := ys)
    hx page (by omega) (by omega) h0 h1 k
  rw [show 12 = 8+4 by rfl, combine, e₁]
  let a := x.val/4
  let d := x.val%4*16+y.val/16
  let p := ys ++ [digit a,digit d]
  have len : p.length = ys.length+2 := by simp [p]
  rw [←len,hi] at k₁
  have done := padOne (b := b) (ys := p)
    (log := send xs (ys.length+1) d (fetch (i+1) y
      (.debit :: send xs ys.length a (fetch i x (.debit :: log)))))
    page (by omega) k₁ (by omega)
  simpa [p,a,d,two_eq,pair] using done

end Streaming

end Codec.Loops
