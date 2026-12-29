import CodecDecode.Groups

namespace Codec.Decoders
open Air Loops

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {xs : Array Byte} {ys : Bytes} {r : Regs} {i cap b x y z w n : Nat} {log : History}

theorem trailing (hx : xs.size ≤ 5464) (room : ys.length < cap)
    (k : Group r xs i ys.length x y z w n) (small : n < 3) (more : i+4 < xs.size) :
    Ready .decode xs cap b (active 15 r xs (1::ys) cap (b+0) log)
      (bad 2 0 28 ys log) := by
  refine ⟨room,?_⟩
  dsimp only [bad,terminal]
  dw [k.pos,k.use,k.len,k.err]

theorem check1 (hx : xs.size ≤ 5464) (last : i+4 = xs.size)
    (k : Group r xs i ys.length x y z w 1)
    (sx : x < 64) (sy : y < 64) (sz : z < 64) (sw : w < 64)
    (test : join x y z w/65536*65536 = join x y z w) :
    Travel xs cap 15 r ys log 6 0 32 ys log
      (fun u => Word u xs i ys.length (join x y z w) 1) := by
  intro b
  simp only [join,Nat.mul_comm x 262144,Nat.mul_comm _ 65536] at test
  dw [Nat.mul_comm x 262144,Nat.mul_comm _ 65536,k.use,k.first,k.second,k.third,k.fourth,k.pos,k.len,test]
  refine ⟨?_,by simp [lookup,k.use],?_,?_,?_⟩
  · constructor <;> simp [lookup,k.pos,k.len,k.base,k.off,k.dst,k.err]
  all_goals simp [lookup,join,Nat.mul_comm x 262144]

theorem check2 (hx : xs.size ≤ 5464) (last : i+4 = xs.size)
    (k : Group r xs i ys.length x y z w 2)
    (sx : x < 64) (sy : y < 64) (sz : z < 64) (sw : w < 64)
    (test : join x y z w/256*256 = join x y z w) :
    Travel xs cap 15 r ys log 7 0 32 ys log
      (fun u => Word u xs i ys.length (join x y z w) 2) := by
  intro b
  simp only [join,Nat.mul_comm x 262144] at test
  dw [Nat.mul_comm x 262144,Nat.mul_comm _ 65536,k.use,k.first,k.second,k.third,k.fourth,k.pos,k.len,test]
  refine ⟨?_,by simp [lookup,k.use],?_,?_,?_⟩
  · constructor <;> simp [lookup,k.pos,k.len,k.base,k.off,k.dst,k.err]
  all_goals simp [lookup,join,Nat.mul_comm x 262144]

theorem check3 (k : Group r xs i ys.length x y z w 3)
    (sx : x < 64) (sy : y < 64) (sz : z < 64) (sw : w < 64) :
    Travel xs cap 15 r ys log 5 0 32 ys log
      (fun u => Word u xs i ys.length (join x y z w) 3) := by
  intro b
  dw [Nat.mul_comm x 262144,Nat.mul_comm _ 65536,k.use,k.first,k.second,k.third,k.fourth]
  refine ⟨?_,by simp [lookup,k.use],?_,?_,?_⟩
  · constructor <;> simp [lookup,k.pos,k.len,k.base,k.off,k.dst,k.err]
  all_goals simp [lookup,join,Nat.mul_comm x 262144]

theorem check4 (hx : xs.size ≤ 5464) (last : i+4 = xs.size)
    (k : Group r xs i ys.length x y z w 1)
    (sx : x < 64) (sy : y < 64) (sz : z < 64) (sw : w < 64)
    (room : ys.length < cap)
    (test : join x y z w/65536*65536 ≠ join x y z w) :
    Ready .decode xs cap b (active 15 r xs (1::ys) cap (b+0) log)
      (bad 5 0 34 ys log) := by
  refine ⟨room,?_⟩
  dsimp only [bad,terminal]
  simp only [join,Nat.mul_comm x 262144,Nat.mul_comm _ 65536] at test
  dw [Nat.mul_comm x 262144,Nat.mul_comm _ 65536,k.use,k.first,k.second,k.third,k.fourth,k.pos,k.len,test,k.err]

theorem check5 (hx : xs.size ≤ 5464) (last : i+4 = xs.size)
    (k : Group r xs i ys.length x y z w 2)
    (sx : x < 64) (sy : y < 64) (sz : z < 64) (sw : w < 64)
    (room : ys.length < cap)
    (test : join x y z w/256*256 ≠ join x y z w) :
    Ready .decode xs cap b (active 15 r xs (1::ys) cap (b+0) log)
      (bad 6 0 38 ys log) := by
  refine ⟨room,?_⟩
  dsimp only [bad,terminal]
  simp only [join,Nat.mul_comm x 262144] at test
  dw [Nat.mul_comm x 262144,Nat.mul_comm _ 65536,k.use,k.first,k.second,k.third,k.fourth,k.pos,k.len,test,k.err]

end Codec.Decoders
