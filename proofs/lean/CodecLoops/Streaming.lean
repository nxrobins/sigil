import CodecLoops.Steps

namespace Codec.Loops
open Air

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Streaming

structure Keys (r : Regs) (xs : Array Byte) (i j c d : Nat) : Prop where
  base : r 0 = some 1024
  len : r 1 = some xs.size
  dst : r 2 = some (delta xs)
  index : r 9 = some i
  offset : r 10 = some j
  carry : r 11 = some c
  divisor : r 12 = some d

theorem start (xs : Array Byte) (b : Nat) (hx : xs.size ≤ 4096) :
    let n := (xs.size+2)/3*4
    ∃ r, advance .streamEncode 1 (begin xs b) =
       active 1 r xs [] n b [.alloc (delta xs) n] ∧ Keys r xs 0 0 0 4 := by
  dsimp only
  simp (disch := omega) [advance,run,begin,active,step,entry,entry1,List.getElem?_cons,block,perform,act,
    evaluate,compute,guard,Store.base,lookup,if_pos,finish,empty,delta]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem partialGroup {xs : Array Byte} {ys r i c d cap b log} {x : Byte}
    (hx : xs.size ≤ 4096) (page : 1024+xs.size+cap ≤ 65536)
    (room : List.length ys < cap) (read : xs[i]? = some x) (hi : i < xs.size)
    (k : Keys r xs i ys.length c d)
    (hd : (d = 4 ∧ c = 0) ∨ (d = 16 ∧ c ≤ 48)) :
    let a := c + x.val/d
    let residue := x.val - x.val/d*d
    ∃ r', advance .streamEncode 4 (active 1 r xs ys cap (b+2) log) =
      active 1 r' xs (ys ++ [digit a]) cap b
        (send xs ys.length a (fetch i x (.debit :: log))) ∧
      Keys r' xs (i+1) (ys.length+1) (residue * (64/d)) (d*4) := by
  obtain ⟨_,value⟩ := Array.getElem_of_getElem? read
  rcases hd with ⟨rfl,rfl⟩ | ⟨rfl,h⟩
  all_goals
    dsimp only
    walk [k.index,k.len,k.base,k.dst,k.offset,k.carry,k.divisor,value]
    constructor <;> simp [lookup,k.base,k.len,k.dst]

theorem fullGroup {xs : Array Byte} {ys r i c cap b log} {x : Byte}
    (hx : xs.size ≤ 4096) (page : 1024+xs.size+cap ≤ 65536)
    (room : List.length ys+2 ≤ cap) (read : xs[i]? = some x) (hi : i < xs.size)
    (k : Keys r xs i ys.length c 64) (hc : c ≤ 60) :
    let a := c + x.val/64
    let u := x.val - x.val/64*64
    ∃ r', advance .streamEncode 4 (active 1 r xs ys cap (b+3) log) =
      active 1 r' xs (ys ++ [digit a,digit u]) cap b
        (send xs (ys.length+1) u (send xs ys.length a (fetch i x (.debit :: log)))) ∧
      Keys r' xs (i+1) (ys.length+2) 0 4 := by
  obtain ⟨_,value⟩ := Array.getElem_of_getElem? read
  dsimp only
  walk [k.index,k.len,k.base,k.dst,k.offset,k.carry,k.divisor,value]
  constructor <;> simp [lookup,k.base,k.len,k.dst]

end Streaming

end Codec.Loops
