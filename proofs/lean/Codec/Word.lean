import Codec.Alphabet

namespace Codec

-- Reconstruct an unsigned 24-bit quantum before extracting its octets.
def join (a b c d : Nat) := a*262144+b*4096+c*64+d
def hi (n : Nat) := Fin.ofNat 256 (n/65536)
def mid (n : Nat) := Fin.ofNat 256 (n/256 - (n/65536)*256)
def lo (n : Nat) := Fin.ofNat 256 (n - (n/256)*256)

theorem pack (a b c : Byte) :
    join (a.val/4) (a.val%4*16+b.val/16) (b.val%16*4+c.val/64) (c.val%64) =
      group a b c := by
  unfold join group
  omega

theorem unpack (a b c : Byte) :
    hi (group a b c) = a ∧ mid (group a b c) = b ∧ lo (group a b c) = c := by
  refine ⟨Fin.ext ?_,Fin.ext ?_,Fin.ext ?_⟩ <;>
    simp only [hi,mid,lo,group,Fin.val_ofNat] <;> omega

theorem rebuild {n : Nat} (h : n < 16777216) : group (hi n) (mid n) (lo n) = n := by
  simp only [group,hi,mid,lo,Fin.val_ofNat]
  omega

theorem parts {a b c d : Nat} (ha : a < 64) (hb : b < 64) (hc : c < 64) (hd : d < 64) :
    let n := join a b c d
    n < 16777216 ∧ first n = digit a ∧ second n = digit b ∧ third n = digit c ∧
      fourth n = digit d := by
  simp only [first,second,third,fourth,join]
  exact ⟨by omega,congrArg digit (by omega),congrArg digit (by omega),
    congrArg digit (by omega),congrArg digit (by omega)⟩

theorem rebuild_one {a b : Byte} (ha : index a ≠ 64) (hb : index b ≠ 64)
    (n : Nat) (eq : n = join (index a) (index b) 0 0) (ok : n/65536*65536 = n) :
    one (hi n) = [a,b,61,61] := by
  obtain ⟨x,hx⟩ := symbol ha
  obtain ⟨y,hy⟩ := symbol hb
  have h := parts x y (show 0 < 64 by decide) (show 0 < 64 by decide)
  dsimp only at h
  rw [←eq] at h
  have lo0 : lo n = 0 := Fin.ext (by simp [lo,Fin.val_ofNat]; omega)
  have mid0 : mid n = 0 := Fin.ext (by simp [mid,Fin.val_ofNat]; omega)
  have same := rebuild h.1
  rw [lo0,mid0] at same
  simp only [one,same,h.2.1,h.2.2.1,hx,hy]

theorem rebuild_two {a b c : Byte} (ha : index a ≠ 64) (hb : index b ≠ 64)
    (hc : index c ≠ 64) (n : Nat) (eq : n = join (index a) (index b) (index c) 0)
    (ok : n/256*256 = n) : two (hi n) (mid n) = [a,b,c,61] := by
  obtain ⟨x,hx⟩ := symbol ha
  obtain ⟨y,hy⟩ := symbol hb
  obtain ⟨z,hz⟩ := symbol hc
  have h := parts x y z (show 0 < 64 by decide)
  dsimp only at h
  rw [←eq] at h
  have zero : lo n = 0 := Fin.ext (by simp [lo,ok])
  have same := rebuild h.1
  rw [zero] at same
  simp only [two,same,h.2.1,h.2.2.1,h.2.2.2.1,hx,hy,hz]

theorem rebuild_three {a b c d : Byte} (ha : index a ≠ 64) (hb : index b ≠ 64)
    (hc : index c ≠ 64) (hd : index d ≠ 64) :
    let n := join (index a) (index b) (index c) (index d)
    three (hi n) (mid n) (lo n) = [a,b,c,d] := by
  obtain ⟨x,hx⟩ := symbol ha
  obtain ⟨y,hy⟩ := symbol hb
  obtain ⟨z,hz⟩ := symbol hc
  obtain ⟨v,hv⟩ := symbol hd
  have h := parts x y z v
  simp only [three,rebuild h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,hx,hy,hz,hv]

end Codec
