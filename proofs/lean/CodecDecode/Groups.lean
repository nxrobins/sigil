import CodecDecode.Read
import CodecDecode.Schedule

namespace Codec.Decoders
open Air Loops

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {xs : Array Byte} {ys : Bytes} {r : Regs} {i cap b : Nat} {log : History}
  {a v c d : Byte} {tail : Bytes}

-- A segment relates its entering live registers to a new register
-- predicate for any remaining credit. It consumes exactly f debits.
def Travel (xs : Array Byte) (cap pc : Nat) (r : Regs) (ys : Bytes) (log : History)
    (n f pc' : Nat) (front : Bytes) (log' : History) (K : Regs → Prop) :=
  ∀ b, ∃ u, advance .decode n (active pc r xs (1::ys) cap (b+f) log) =
    active pc' u xs (1::front) cap b log' ∧ K u

theorem Travel.thenGo {xs cap pc r ys log n f pc' front log' K m g pc'' acc log'' P}
    (go : Travel xs cap pc r ys log n f pc' front log' K)
    (more : ∀ u, K u → Travel xs cap pc' u front log' m g pc'' acc log'' P) :
    Travel xs cap pc r ys log (n+m) (f+g) pc'' acc log'' P := by
  intro b
  obtain ⟨u,e,h⟩ := go (b+g)
  rw [Nat.add_assoc,Nat.add_comm g] at e
  obtain ⟨v,eq,p⟩ := more u h b
  exact ⟨v,by rw [combine,e,eq],p⟩

theorem Travel.reject {xs cap pc r ys log n f pc' front log' K m g err data history b}
    (go : Travel xs cap pc r ys log n f pc' front log' K)
    (more : ∀ u, K u → Ready .decode xs cap b (active pc' u xs (1::front) cap (b+g) log')
      (bad m g err data history)) :
    Ready .decode xs cap b (active pc r xs (1::ys) cap (b+(f+g)) log)
      (bad (n+m) (f+g) err data history) := by
  obtain ⟨u,e,h⟩ := go (b+g)
  rw [Nat.add_assoc,Nat.add_comm g] at e
  exact before (f := f) e (more u h)

theorem firstPair (hx : xs.size ≤ 5464)
    (k : BK r xs i ys.length) (left : xs.toList.drop i = a::v::c::d::tail)
    (ha : index a ≠ 64) (hv : index v ≠ 64) :
    Travel xs cap 4 r ys log 5 3 12 ys (read4 i a v c d log)
      (fun u => Four u xs i ys.length a v c d) :=
  fun _ => firstTwo hx k left ha hv

theorem group1 (k : Four r xs i ys.length a v c d) (cp : c = 61) (dp : d = 61) :
    Travel xs cap 12 r ys log 3 0 15 ys log
      (fun u => Group u xs i ys.length (index a) (index v) 0 0 1) := by
  subst c d
  intro b
  dw [k.third,k.fourth]
  refine ⟨?_,?_,?_,rfl,rfl,rfl⟩
  · constructor <;> simp [lookup,k.pos,k.len,k.base,k.off,k.dst,k.err]
  · simp [lookup,k.first]
  simp [lookup,k.second]

theorem group2 (k : Four r xs i ys.length a v c d) (hc : index c ≠ 64) (dp : d = 61) :
    Travel xs cap 12 r ys log 5 1 15 ys (answer c log)
      (fun u => Group u xs i ys.length (index a) (index v) (index c) 0 2) := by
  subst d
  have nc := notPad (real_symbol hc)
  have sc := (symbol hc).1
  intro b
  dw [k.third,k.fourth]
  refine ⟨?_,?_,?_,rfl,rfl,rfl⟩
  · constructor <;> simp [lookup,k.pos,k.len,k.base,k.off,k.dst,k.err]
  · simp [lookup,k.first]
  simp [lookup,k.second]

theorem group3 (k : Four r xs i ys.length a v c d) (hc : index c ≠ 64) (hd : index d ≠ 64) :
    Travel xs cap 12 r ys log 6 2 15 ys (answer d (answer c log))
      (fun u => Group u xs i ys.length (index a) (index v) (index c) (index d) 3) := by
  have nc := notPad (real_symbol hc)
  have sc := (symbol hc).1
  have nd := notPad (real_symbol hd)
  have sd := (symbol hd).1
  intro b
  dw [k.third,k.fourth]
  refine ⟨?_,?_,?_,rfl,rfl,rfl⟩
  · constructor <;> simp [lookup,k.pos,k.len,k.base,k.off,k.dst,k.err]
  · simp [lookup,k.first]
  simp [lookup,k.second]

theorem err17 (room : ys.length < cap) (k : Four r xs i ys.length a v c d)
    (cp : c = 61) (dp : d ≠ 61) :
    Ready .decode xs cap b (active 12 r xs (1::ys) cap (b+0) log)
      (bad 2 0 17 ys log) := by
  subst c
  have nd := notPad dp
  refine ⟨room,?_⟩
  dsimp only [bad,terminal]
  dw [k.third,k.fourth,k.err]

theorem err18 (room : ys.length < cap) (k : Four r xs i ys.length a v c d)
    (cp : c ≠ 61) (hc : index c = 64) :
    Ready .decode xs cap b (active 12 r xs (1::ys) cap (b+1) log)
      (bad 2 1 18 ys (answer c log)) := by
  have nc := notPad cp
  refine ⟨room,?_⟩
  dsimp only [bad,terminal]
  dw [k.third,k.err,hc]

theorem err23 (room : ys.length < cap) (k : Four r xs i ys.length a v c d)
    (hc : index c ≠ 64) (dp : d ≠ 61) (hd : index d = 64) :
    Ready .decode xs cap b (active 12 r xs (1::ys) cap (b+2) log)
      (bad 5 2 23 ys (answer d (answer c log))) := by
  have nc := notPad (real_symbol hc)
  have sc := (symbol hc).1
  have nd := notPad dp
  refine ⟨room,?_⟩
  dsimp only [bad,terminal]
  dw [k.third,k.fourth,k.err,hd]

end Codec.Decoders
