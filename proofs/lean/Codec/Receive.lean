import Codec.Decode

namespace Codec.Stream

-- Pending bits are represented by their residue and a power of two.
-- Scale 2 requires one final '='. Scale 0 forbids any further input.
def recv (carry scale : Nat) : Bytes → Option Bytes
  | [] => if scale > 1 then none else some []
  | c::tail =>
    if c = 61 then
      if carry > 0 then none else
      if scale = 16 then recv carry 2 tail else
      if scale = 4 ∨ scale = 2 then recv carry 0 tail else none
    else if scale = 0 ∨ scale = 2 then none else
      let v := value c
      if v = 64 then none else
      let n := carry*64 + v
      if scale = 1 then recv n 64 tail else
        let divisor := scale/4
        let byte := n/divisor
        (recv (n-byte*divisor) divisor tail).map (Fin.ofNat 256 byte :: ·)

def decode (xs : Bytes) := recv 0 1 xs

theorem ended (xs : Bytes) : recv 0 0 xs = if xs = [] then some [] else none := by
  cases xs <;> simp [recv]

theorem waiting (xs : Bytes) : recv 0 2 xs = if xs = [61] then some [] else none := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    by_cases eq : a = 61 <;> simp [recv,eq,ended]

theorem r1 (a : Byte) (xs : Bytes) : recv 0 1 (a::xs) =
    if index a = 64 then none else recv (index a) 64 xs := by
  by_cases h : a = 61
  · subst a; simp [recv,pad]
  simp [recv,h,(octets a).1]

theorem r64 (a : Nat) (b : Byte) (xs : Bytes) :
    let n := a*64+index b
    recv a 64 (b::xs) = if index b = 64 then none
      else (recv (n%16) 16 xs).map (Fin.ofNat 256 (n/16) :: ·) := by
  by_cases h : b = 61
  · subst b; simp [recv,pad]
  simp [recv,h,(octets b).1,show a*64+index b - (a*64+index b)/16*16 =
    (a*64+index b)%16 by omega]

theorem r16 (a : Nat) (c : Byte) (xs : Bytes) :
    let n := a*64+index c
    recv a 16 (c::xs) = if c = 61 then
        if a = 0 ∧ xs = [61] then some [] else none
      else if index c = 64 then none
      else (recv (n%4) 4 xs).map (Fin.ofNat 256 (n/4) :: ·) := by
  by_cases h : c = 61
  · by_cases z : a = 0
    · simp [recv,h,z,waiting]
    simp [recv,h,z,Nat.pos_of_ne_zero z]
  simp [recv,h,(octets c).1,show a*64+index c - (a*64+index c)/4*4 =
    (a*64+index c)%4 by omega]

theorem r4 (a : Nat) (d : Byte) (xs : Bytes) :
    recv a 4 (d::xs) = if d = 61 then
        if a = 0 ∧ xs = [] then some [] else none
      else if index d = 64 then none
      else (recv 0 1 xs).map (Fin.ofNat 256 (a*64+index d) :: ·) := by
  by_cases h : d = 61
  · by_cases z : a = 0
    · simp [recv,h,z,ended]
    simp [recv,h,z,Nat.pos_of_ne_zero z]
  simp [recv,h,(octets d).1]

theorem arithmetic {a b c d : Nat} (hc : c < 64) (hd : d < 64) :
    let p := a*64+b
    let q := p%16*64+c
    let n := join a b c d
    Fin.ofNat 256 (p/16) = hi n ∧ Fin.ofNat 256 (q/4) = mid n ∧
      Fin.ofNat 256 (q%4*64+d) = lo n := by
  dsimp only [hi,mid,lo,join]
  exact ⟨congrArg (Fin.ofNat 256) (by omega),congrArg (Fin.ofNat 256) (by omega),
    congrArg (Fin.ofNat 256) (by omega)⟩

theorem clean_one (a b : Nat) :
    let n := join a b 0 0
    n/65536*65536 = n ↔ (a*64+b)%16 = 0 := by
  dsimp only [join]; omega

theorem clean_two (a b c : Nat) :
    let n := join a b c 0
    n/256*256 = n ↔ ((a*64+b)%16*64+c)%4 = 0 := by
  dsimp only [join]; omega

theorem same (xs : Bytes) : recv 0 1 xs = Block.scan xs := by
  match xs with
  | [] => rfl
  | [a] =>
    rw [r1,Block.scan] <;> try solve | simp
    split <;> rfl
  | [a,b] =>
    rw [r1,Block.scan] <;> try solve | simp
    split
    · rfl
    rw [r64]
    split <;> rfl
  | [a,b,c] =>
    rw [r1,Block.scan] <;> try solve | simp
    split
    · rfl
    rw [r64]
    split
    · rfl
    rw [r16]
    simp only [reduceCtorEq,and_false,↓reduceIte]
    split <;> try rfl
    split <;> rfl
  | a::b::c::d::tail =>
    rw [r1,Block.scan] <;> try solve | simp
    split
    · rfl
    rw [r64]
    split
    · rfl
    rw [r16]
    by_cases hc : c = 61
    · have hi' := (arithmetic (a := index a) (b := index b)
        (show 0 < 64 by decide) (show 0 < 64 by decide)).1
      simp only [hc,↓reduceIte,clean_one,List.cons.injEq,hi']
      split <;> split <;> first | rfl | grind
    rw [if_neg hc,if_neg hc]
    by_cases bad : index c = 64
    · simp [bad]
    rw [if_neg bad,if_neg bad,r4]
    by_cases hd : d = 61
    · obtain ⟨x,y,_⟩ := arithmetic (a := index a) (b := index b) (symbol bad).1
        (show 0 < 64 by decide)
      simp only [hd,↓reduceIte,clean_two,x,y]
      split <;> split <;> first | rfl | grind
    rw [if_neg hd,if_neg hd]
    by_cases bad' : index d = 64
    · simp [bad']
    obtain ⟨x,y,z⟩ := arithmetic (a := index a) (b := index b) (symbol bad).1 (symbol bad').1
    rw [if_neg bad',if_neg bad',same tail,x,y,z]
    cases Block.scan tail <;> rfl

theorem correct (xs : Bytes) : Decodes xs (decode xs) := by
  rw [decode,same,←Block.length_check]
  exact Block.correct xs

end Codec.Stream
