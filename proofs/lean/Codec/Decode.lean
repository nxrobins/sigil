import Codec.Word

namespace Codec
namespace Block

def scan : Bytes → Option Bytes
  | [] => some []
  | a::b::c::d::tail =>
    if index a = 64 then none else
    if index b = 64 then none else
    if c = 61 then
      let n := join (index a) (index b) 0 0
      if d = 61 ∧ tail = [] ∧ n/65536*65536 = n then some [hi n] else none
    else if index c = 64 then none else
    if d = 61 then
      let n := join (index a) (index b) (index c) 0
      if tail = [] ∧ n/256*256 = n then some [hi n,mid n] else none
    else if index d = 64 then none else
      let n := join (index a) (index b) (index c) (index d)
      (scan tail).map fun rest => hi n :: mid n :: lo n :: rest
  | _ => none

def decode (xs : Bytes) :=
  if xs.length/4*4 = xs.length then scan xs else none

theorem sound (xs : Bytes) {ys} (ok : scan xs = some ys) : format ys = xs := by
  match xs with
  | [] => simp [scan] at ok; subst ys; rfl
  | [_] | [_,_] | [_,_,_] => simp [scan] at ok
  | a::b::c::d::tail =>
    rw [scan] at ok
    by_cases ha : index a = 64
    · simp [ha] at ok
    by_cases hb : index b = 64
    · simp [hb] at ok
    rw [if_neg ha,if_neg hb] at ok
    by_cases cp : c = 61
    · rw [if_pos cp] at ok
      dsimp only at ok
      split at ok
      · rename_i ht
        obtain ⟨rfl,rfl,valid⟩ := ht
        subst c
        cases ok
        rw [format]
        exact rebuild_one ha hb _ rfl valid
      · contradiction
    rw [if_neg cp] at ok
    by_cases hc : index c = 64
    · simp [hc] at ok
    rw [if_neg hc] at ok
    by_cases dp : d = 61
    · rw [if_pos dp] at ok
      dsimp only at ok
      split at ok
      · rename_i ht
        obtain ⟨rfl,valid⟩ := ht
        subst d
        cases ok
        rw [format]
        exact rebuild_two ha hb hc _ rfl valid
      · contradiction
    rw [if_neg dp] at ok
    by_cases hd : index d = 64
    · simp [hd] at ok
    rw [if_neg hd] at ok
    cases rest : scan tail with
    | none => simp [rest] at ok
    | some bytes =>
      simp only [rest,Option.map_some,Option.some.injEq] at ok
      subst ys
      rw [format,sound tail rest]
      rw [show three _ _ _ = [a,b,c,d] from rebuild_three ha hb hc hd]
      rfl

theorem read_one (a : Byte) : scan (one a) = some [a] := by
  have x : a.val/4 < 64 := by omega
  have y : a.val%4*16 < 64 := by omega
  have eq : join (a.val/4) (a.val%4*16) 0 0 = group a 0 0 := by
    simpa using pack a 0 0
  have clean : group a 0 0 / 65536 * 65536 = group a 0 0 := by simp [group]
  simp only [one_eq,scan,recover x,recover y,if_neg (Nat.ne_of_lt x),if_neg (Nat.ne_of_lt y),
    ↓reduceIte,eq,clean,true_and,(unpack a 0 0).1]

theorem read_two (a b : Byte) : scan (two a b) = some [a,b] := by
  have x : a.val/4 < 64 := by omega
  have y : a.val%4*16 + b.val/16 < 64 := by omega
  have z : b.val%16*4 < 64 := by omega
  have eq : join (a.val/4) (a.val%4*16 + b.val/16) (b.val%16*4) 0 = group a b 0 := by
    simpa using pack a b 0
  have clean : group a b 0 / 256 * 256 = group a b 0 := by
    simp only [group,Fin.val_zero]; omega
  simp only [two_eq,scan,recover x,recover y,recover z,unpadded z,
    if_neg (Nat.ne_of_lt x),if_neg (Nat.ne_of_lt y),if_neg (Nat.ne_of_lt z),
    ↓reduceIte,eq,clean,true_and,(unpack a b 0).1,(unpack a b 0).2.1]

theorem read_three (a b c : Byte) (tail : Bytes) :
    scan (three a b c ++ tail) = (scan tail).map (fun xs => a::b::c::xs) := by
  have x : a.val/4 < 64 := by omega
  have y : a.val%4*16 + b.val/16 < 64 := by omega
  have z : b.val%16*4 + c.val/64 < 64 := by omega
  have t : c.val%64 < 64 := by omega
  obtain ⟨h,m,l⟩ := unpack a b c
  simp only [three_eq,List.cons_append,List.nil_append,scan,recover x,recover y,recover z,
    recover t,unpadded z,unpadded t,if_neg (Nat.ne_of_lt x),if_neg (Nat.ne_of_lt y),
    if_neg (Nat.ne_of_lt z),if_neg (Nat.ne_of_lt t),↓reduceIte,pack,h,m,l]

theorem complete (xs : Bytes) : scan (format xs) = some xs := by
  match xs with
  | [] => rfl
  | [a] => rw [format]; exact read_one a
  | [a,b] => rw [format]; exact read_two a b
  | a::b::c::tail =>
    rw [format,read_three,complete tail]
    rfl

theorem scan_eq {xs ys} : scan xs = some ys ↔ format ys = xs := by
  exact ⟨sound xs,fun eq => eq ▸ complete ys⟩

theorem length_check (xs : Bytes) : decode xs = scan xs := by
  unfold decode
  split
  · rfl
  · rename_i bad
    cases h : scan xs with
    | none => rfl
    | some ys =>
      rw [←sound xs h] at bad
      exact False.elim (bad (shape ys).1)

theorem correct (xs : Bytes) : Decodes xs (decode xs) := by
  rw [length_check]
  cases ok : scan xs with
  | some ys => exact sound xs ok
  | none =>
    rintro ⟨ys,h⟩
    rw [←h,complete] at ok
    contradiction

end Block
end Codec
