import Expressions.Contract

namespace Expressions

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def word8 (a b c d e f g h : Byte) : Word :=
  h ++ g ++ f ++ e ++ d ++ c ++ b ++ a

theorem unpack (w : Word) :
    word8 (octet w 0) (octet w 8) (octet w 16) (octet w 24)
      (octet w 32) (octet w 40) (octet w 48) (octet w 56) = w := by
  unfold word8 octet
  repeat rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  exact BitVec.extractLsb'_eq_self

def head? : Bytes → Option (Token × Bytes)
  | [] => none
  | t::xs =>
    match t.toNat with
    | 0 =>
      match xs with
      | a::b::c::d::e::f::g::h::ys => some (.lit (word8 a b c d e f g h),ys)
      | _ => none
    | 1 => some (.one .neg,xs)
    | 2 => some (.one .complement,xs)
    | 3 => some (.two .add,xs)
    | 4 => some (.two .sub,xs)
    | 5 => some (.two .mul,xs)
    | 6 => some (.two .band,xs)
    | 7 => some (.two .bor,xs)
    | 8 => some (.two .xor,xs)
    | _ => none

theorem head_ok (t : Token) (xs : Bytes) : head? (t.bytes ++ xs) = some (t,xs) := by
  cases t with
  | lit w =>
    change some (Token.lit (word8 (octet w 0) (octet w 8) (octet w 16) (octet w 24)
      (octet w 32) (octet w 40) (octet w 48) (octet w 56)),xs) = _
    rw [unpack]
  | one o => cases o <;> rfl
  | two o => cases o <;> rfl

def scan : Nat → Bytes → Option (List Token)
  | _,[] => some []
  | 0,_::_ => none
  | n+1,x::xs => do
    let (op,rest) ← head? (x::xs)
    return op :: (← scan n rest)

theorem token_size (t : Token) : 1 ≤ t.bytes.length := by
  cases t with
  | lit w => exact Nat.succ_pos _
  | one o => cases o <;> decide
  | two o => cases o <;> decide

theorem scan_enc (ts : List Token) {n} (enough : ts.length ≤ n) :
    scan n (ts.flatMap Token.bytes) = some ts := by
  induction ts generalizing n with
  | nil => cases n <;> rfl
  | cons t ts ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      rw [List.flatMap_cons]
      have h := head_ok t (ts.flatMap Token.bytes)
      cases eq : t.bytes ++ ts.flatMap Token.bytes with
      | nil => rw [eq] at h; contradiction
      | cons b bs =>
        rw [eq] at h
        rw [scan,h]
        simp [ih (Nat.le_of_succ_le_succ enough)]

theorem source_length (ts : List Token) : ts.length ≤ (ts.flatMap Token.bytes).length := by
  induction ts with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    have := token_size x
    omega

def tokenize (xs : Bytes) : Option (List Token) := do
  let ts ← scan xs.length xs
  guard (ts.flatMap Token.bytes = xs)
  return ts

theorem tokenized (xs : Bytes) (ts : List Token) :
    tokenize xs = some ts ↔ ts.flatMap Token.bytes = xs := by
  constructor
  · unfold tokenize
    cases h : scan xs.length xs with
    | none => simp
    | some us =>
      by_cases ok : us.flatMap Token.bytes = xs
      · simp [guard,ok]; rintro rfl; exact ok
      simp [guard,ok,failure]
  rintro rfl
  rw [tokenize,scan_enc ts (source_length ts)]
  simp [guard]

end Expressions
