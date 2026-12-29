import CodecDecode.BlockPlan
import CodecDecode.Start

namespace Codec.Decoders
open Air Loops

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def prepB (xs : Array Byte) (b : Nat) :=
  ([.lit 3 4, .bin .div 2 1 3, .lit 7 3, .bin .mul 6 2 7,
    .lit 8 1, .bin .add 5 6 8, .alloc 4 5, .lit 10 1, .store 4 10] : List Op).foldl
    (perform (spec .decode) true) (begin xs b)

theorem preB (xs : Array Byte) (b : Nat) (hx : xs.size ≤ 5464) :
    let cap := xs.size/4*3+1
    ∃ r, setup (spec .decode) (prepB xs b) 4 =
      active 0 r xs [1] cap b (initLog xs cap) ∧
      r 0 = some 1024 ∧ r 1 = some xs.size ∧ r 4 = some (delta xs) ∧
      r 11 = some (packed xs 1) ∧ r 2 = some (xs.size/4) := by
  let cap := xs.size/4*3+1
  have part : ∃ r, prepB xs b = active 0 r xs [1] cap b (initLog xs cap) ∧
      r 0 = some 1024 ∧ r 1 = some xs.size ∧ r 4 = some (delta xs) ∧ r 2 = some (xs.size/4) := by
    dw [prepB,initLog,cap]
  obtain ⟨r,eq,h0,h1,hd,h2⟩ := part
  rw [eq,setup_eq _ xs cap b r 4 hd (by decide) hx]
  refine ⟨_,rfl,?_⟩
  simp [lookup,h0,h1,hd,h2]

theorem bEntry (xs : Array Byte) (b : Nat) :
    advance .decode 1 (begin xs b) =
      finish (([.lit 17 4, .bin .mul 16 2 17, .bin .eq 15 16 1] : List Op).foldl
      (perform (spec .decode) true) (setup (spec .decode) (prepB xs b) 4)) (.branch 15 1 2 4) := by
  simp only [advance,run,step,begin,entry,entry2,List.getElem?_cons,block,setup,prepB,
    List.foldl_cons,List.foldl_nil,if_true]

theorem startB (xs : Array Byte) (b : Nat) (hx : xs.size ≤ 5464)
    (len : xs.size/4*4 = xs.size) :
    ∃ r, advance .decode 3 (begin xs b) =
      active 4 r xs [1] (bc xs) b (initLog xs (bc xs)) ∧ BK r xs 0 0 := by
  obtain ⟨r,eq,h0,h1,hd,he,h2⟩ := preB xs b hx
  rw [show 3 = 1+2 by rfl,combine,bEntry,eq]
  dw [bc,h1,h2,len]
  constructor <;> simp [lookup,h0,h1,hd,he]

theorem shortB (xs : Array Byte) (b : Nat) (hx : xs.size ≤ 5464)
    (len : xs.size/4*4 ≠ xs.size) :
    Ready .decode xs (bc xs) b (begin xs b) (bad 1 0 2 [] (initLog xs (bc xs))) := by
  obtain ⟨r,eq,h0,h1,hd,he,h2⟩ := preB xs b hx
  refine ⟨by simp [bad,bc],?_⟩
  dsimp only [bad,terminal]
  rw [bEntry,eq]
  dw [bc,h1,h2,he,len]

theorem endB {xs : Array Byte} {ys : Bytes} {i r b log}
    (hx : xs.size ≤ 5464) (room : ys.length < bc xs) (k : BK r xs i ys.length)
    (last : i = xs.size) :
    Ready .decode xs (bc xs) b (active 4 r xs (1::ys) (bc xs) (b+1) log)
      (good 1 6 ys log) := by
  refine ⟨room,?_⟩
  dsimp only [good,terminal]
  dw [k.pos,k.len,k.dst,k.off]

end Codec.Decoders
