import CodecDecode.Base

namespace Codec.Decoders
open Air Loops

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {xs : Array Byte} {ys : Bytes} {r : Regs} {i cap b : Nat} {log : History}
  {a v c d : Byte} {tail : Bytes}

def read4 (i : Nat) (a v c d : Byte) (log : History) :=
  fetch (i+3) d (fetch (i+2) c (answer v (fetch (i+1) v (answer a (fetch i a (.debit::log))))))

structure Four (r : Regs) (xs : Array Byte) (i j : Nat) (a v c d : Byte) : Prop
    extends BK r xs i j where
  first : r 21 = some (index a)
  second : r 24 = some (index v)
  third : r 29 = some c.val
  fourth : r 33 = some d.val

structure Group (r : Regs) (xs : Array Byte) (i j x y z w n : Nat) : Prop
    extends BK r xs i j where
  first : r 21 = some x
  second : r 24 = some y
  use : r 41 = some n
  third : r 42 = some z
  fourth : r 43 = some w

structure Word (r : Regs) (xs : Array Byte) (i j m n : Nat) : Prop
    extends BK r xs i j where
  use : r 41 = some n
  word : r 59 = some m
  fst : r 68 = some (m/65536)
  pair : r 70 = some (m/256)

theorem four_reads (left : xs.toList.drop i = a::v::c::d::tail) :
    xs[i]? = some a ∧ xs[i+1]? = some v ∧ xs[i+2]? = some c ∧ xs[i+3]? = some d ∧
    xs.toList.drop (i+4) = tail ∧ i+4+tail.length = xs.size := by
  have last := next (next (next left))
  have endPos := (Array.getElem_of_getElem? (get last)).choose
  have eq := congrArg List.length left
  simp at eq
  exact ⟨get left,get (next left),get (next (next left)), get last,next last,by omega⟩

theorem firstTwo (hx : xs.size ≤ 5464)
    (k : BK r xs i ys.length) (left : xs.toList.drop i = a::v::c::d::tail)
    (ha : index a ≠ 64) (hv : index v ≠ 64) :
    ∃ u, advance .decode 5 (active 4 r xs (1::ys) cap (b+3) log) =
      active 12 u xs (1::ys) cap b (read4 i a v c d log) ∧ Four u xs i ys.length a v c d := by
  obtain ⟨ra,rv,rc,rd,_,len⟩ := four_reads left
  obtain ⟨_,xa⟩ := Array.getElem_of_getElem? ra
  obtain ⟨_,xv⟩ := Array.getElem_of_getElem? rv
  obtain ⟨_,xc⟩ := Array.getElem_of_getElem? rc
  obtain ⟨_,xd⟩ := Array.getElem_of_getElem? rd
  have sa := (symbol ha).1
  have sv := (symbol hv).1
  dw [read4,k.pos,k.len,k.base,xa,xv,xc,xd]
  simp [Nat.add_assoc]
  refine ⟨?_,rfl,rfl,rfl,rfl⟩
  constructor <;> simp [lookup,k.pos,k.len,k.base,k.off,k.dst,k.err]

theorem badA (hx : xs.size ≤ 5464)
    (k : BK r xs i ys.length) (left : xs.toList.drop i = a::v::c::d::tail)
    (room : ys.length < cap) (ha : index a = 64) :
    Ready .decode xs cap b (active 4 r xs (1::ys) cap (b+3) log)
      (bad 2 3 7 ys (read4 i a v c d log)) := by
  obtain ⟨ra,rv,rc,rd,_,len⟩ := four_reads left
  obtain ⟨_,xa⟩ := Array.getElem_of_getElem? ra
  obtain ⟨_,xv⟩ := Array.getElem_of_getElem? rv
  obtain ⟨_,xc⟩ := Array.getElem_of_getElem? rc
  obtain ⟨_,xd⟩ := Array.getElem_of_getElem? rd
  refine ⟨room,?_⟩
  dsimp only [bad,terminal]
  dw [read4,k.pos,k.len,k.base,k.err,xa,xv,xc,xd,ha]
  simp [Nat.add_assoc,lookup,k.err]

theorem badB (hx : xs.size ≤ 5464)
    (k : BK r xs i ys.length) (left : xs.toList.drop i = a::v::c::d::tail)
    (room : ys.length < cap) (ha : index a ≠ 64) (hv : index v = 64) :
    Ready .decode xs cap b (active 4 r xs (1::ys) cap (b+3) log)
      (bad 4 3 10 ys (read4 i a v c d log)) := by
  obtain ⟨ra,rv,rc,rd,_,len⟩ := four_reads left
  obtain ⟨_,xa⟩ := Array.getElem_of_getElem? ra
  obtain ⟨_,xv⟩ := Array.getElem_of_getElem? rv
  obtain ⟨_,xc⟩ := Array.getElem_of_getElem? rc
  obtain ⟨_,xd⟩ := Array.getElem_of_getElem? rd
  have sa := (symbol ha).1
  refine ⟨room,?_⟩
  dsimp only [bad,terminal]
  dw [read4,k.pos,k.len,k.base,k.err,xa,xv,xc,xd,hv]
  simp [Nat.add_assoc,lookup,k.err]

end Codec.Decoders
