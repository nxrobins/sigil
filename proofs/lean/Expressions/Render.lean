import Expressions.Contract

namespace Expressions

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def octets (s : String) : Bytes := s.toByteArray.data.toList.map UInt8.toBitVec

theorem joined (s t : String) : octets (s ++ t) = octets s ++ octets t := by
  simp [octets,String.toByteArray_append,ByteArray.data_append]

theorem line_inj {x y : Word} (same : line x = line y) : x = y := by
  have h := congrArg (List.map UInt8.ofBitVec) same
  have recover : (fun x : UInt8 => UInt8.ofBitVec x.toBitVec) = id := rfl
  simp only [line,String.toUTF8,List.map_map,Function.comp_def,recover,List.map_id] at h
  have eq := String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp h))
  rw [String.append_left_inj,Int.toString_eq_repr,Int.toString_eq_repr,Int.repr_inj] at eq
  exact BitVec.toInt_inj.mp eq

theorem decimal_byte (d : Nat) (h : d < 10) :
    octets (String.ofList [d.digitChar]) = [BitVec.ofNat 8 (48+d)] := by
  have H : ∀ x : Fin 10, octets (String.ofList [x.val.digitChar]) =
      [BitVec.ofNat 8 (48+x.val)] := by decide +kernel
  exact H ⟨d,h⟩

-- Write right to left, starting with the newline already in memory.
-- A nonpositive accumulator handles INT64_MIN without negating it.
def digits : Nat → Int → Bytes → Option Bytes
  | 0,_,_ => none
  | k+1,z,tail =>
    let next := BitVec.ofNat 8 (48 - z.tmod 10).toNat :: tail
    let q := z.tdiv 10
    if q < 0 then digits k q next else some next

theorem digits_ok {n k : Nat} (space : (Nat.toDigits 10 n).length ≤ k) (tail) :
    digits k (-↑n) tail = some (octets n.repr ++ tail) := by
  induction k generalizing n tail with
  | zero =>
    have := Nat.length_toDigits_pos (b := 10) (n := n)
    omega
  | succ k ih =>
    have q : (-↑n : Int).tdiv 10 = -↑(n/10) := by rw [Int.neg_tdiv,Int.ofNat_tdiv]; rfl
    have r : (48 - (-↑n : Int).tmod 10).toNat = 48+n%10 := by
      rw [Int.neg_tmod,show (↑n : Int).tmod 10 = ↑(n%10) from (Int.ofNat_tmod n 10).symm]
      omega
    simp only [digits,q,r]
    by_cases lo : n < 10
    · rw [if_neg (by omega),Nat.repr_eq_ofList_toDigits,Nat.toDigits_of_lt_base lo,
        decimal_byte n lo,Nat.mod_eq_of_lt lo]
      rfl
    have h := Nat.toDigits_of_base_le (by decide : 1 < 10) (Nat.le_of_not_lt lo)
    rw [h,List.length_append,List.length_singleton] at space
    rw [if_pos (by omega),ih (Nat.le_of_succ_le_succ space),
      Nat.repr_eq_ofList_toDigits (n := n),h,String.ofList_append,joined,
      decimal_byte _ (Nat.mod_lt n (by decide)),List.append_assoc]
    rfl

def render (w : Word) : Option Bytes := do
  let acc := if w.toInt > 0 then -w.toInt else w.toInt
  let ds ← digits 19 acc [10]
  return if w.toInt < 0 then 45::ds else ds

theorem positions (w : Word) :
    0 < (Nat.toDigits 10 w.toInt.natAbs).length ∧
    (Nat.toDigits 10 w.toInt.natAbs).length ≤ 19 := by
  refine ⟨Nat.length_toDigits_pos,(Nat.length_toDigits_le_iff (by decide) (by decide)).mpr ?_⟩
  have lo := BitVec.le_toInt w
  have hi := BitVec.toInt_lt (x := w)
  omega

theorem rendered (w : Word) : render w = some (line w) := by
  have hz : (if w.toInt > 0 then -w.toInt else w.toInt) = -↑w.toInt.natAbs := by
    split <;> omega
  unfold render
  simp only [hz,digits_ok (positions w).2,Option.bind_eq_bind,Option.bind_some]
  change some _ = some (octets (toString w.toInt ++ "\n"))
  rw [joined,Int.toString_eq_repr]
  cases w.toInt with
  | ofNat n =>
    rw [if_neg (show ¬Int.ofNat n < 0 from Int.not_lt.mpr (Int.natCast_nonneg n))]
    rfl
  | negSucc n =>
    rw [if_pos (by omega)]
    change _ = some (octets ("-" ++ n.succ.repr) ++ _)
    rw [joined]
    rfl

theorem digit_width (n : Nat) :
    (octets n.repr).length = (Nat.toDigits 10 n).length := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 10
    · rw [Nat.repr_eq_ofList_toDigits,Nat.toDigits_of_lt_base h,decimal_byte n h]
      rfl
    have step := Nat.toDigits_of_base_le (by decide : 1 < 10) (Nat.le_of_not_lt h)
    rw [Nat.repr_eq_ofList_toDigits,step,String.ofList_append,joined,
      decimal_byte _ (Nat.mod_lt n (by decide)),List.length_append,List.length_append]
    exact congrArg (· + 1) (ih (n/10) (by omega))

theorem length_line (w : Word) : 2 ≤ (line w).length ∧ (line w).length ≤ 21 := by
  have hs := positions w
  change 2 ≤ (octets (toString w.toInt ++ "\n")).length ∧
    (octets (toString w.toInt ++ "\n")).length ≤ 21
  rw [joined,Int.toString_eq_repr,List.length_append]
  have nl : (octets "\n").length = 1 := rfl
  cases hw : w.toInt with
  | ofNat n =>
    rw [hw] at hs
    change 0 < (Nat.toDigits 10 n).length ∧ (Nat.toDigits 10 n).length ≤ 19 at hs
    change 2 ≤ (octets n.repr).length + _ ∧ (octets n.repr).length + _ ≤ 21
    rw [digit_width]
    omega
  | negSucc n =>
    rw [hw,Int.natAbs_negSucc] at hs
    change 2 ≤ (octets ("-" ++ n.succ.repr)).length + _ ∧
      (octets ("-" ++ n.succ.repr)).length + _ ≤ 21
    rw [joined,List.length_append,digit_width]
    have minus : (octets "-").length = 1 := rfl
    omega

end Expressions
