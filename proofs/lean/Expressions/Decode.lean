import Expressions.Target

namespace Expressions

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def decodeWord (a b c d e f g h i j : Byte) : Word :=
  j.extractLsb' 0 1 ++ i.extractLsb' 0 7 ++ h.extractLsb' 0 7 ++ g.extractLsb' 0 7 ++
  f.extractLsb' 0 7 ++ e.extractLsb' 0 7 ++ d.extractLsb' 0 7 ++ c.extractLsb' 0 7 ++
  b.extractLsb' 0 7 ++ a.extractLsb' 0 7

theorem sign_bit (w : Word) : (signGroup w).extractLsb' 0 1 = w.extractLsb' 63 1 := by
  unfold signGroup
  generalize w.extractLsb' 63 1 = q
  revert q
  decide +kernel

theorem long_word (w : Word) :
    decodeWord (group w 0) (group w 7) (group w 14) (group w 21) (group w 28)
      (group w 35) (group w 42) (group w 49) (group w 56) (signGroup w) = w := by
  unfold decodeWord group
  rw [sign_bit]
  simp only [BitVec.extractLsb'_append_eq_right]
  repeat rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  exact BitVec.extractLsb'_eq_self

def immediate : Bytes → Option (Ins × Bytes)
  | [] => none
  | a::tail =>
    if a = 127 then some (.minus,tail) else
    match tail with
    | b::c::d::e::f::g::h::i::j::rest => some (.imm (decodeWord a b c d e f g h i j),rest)
    | _ => none

def next? : Bytes → Option (Ins × Bytes)
  | [] => none
  | t::xs =>
    match t.toNat with
    | 66 => immediate xs
    | 124 => some (.add,xs)
    | 125 => some (.sub,xs)
    | 126 => some (.mul,xs)
    | 131 => some (.band,xs)
    | 132 => some (.bor,xs)
    | 133 => some (.xor,xs)
    | _ => none

theorem next_ok (op : Ins) (xs : Bytes) :
    next? (op.bytes ++ xs) = some (op,xs) := by
  cases op <;> try rfl
  rename_i w
  have : group w 0 ≠ 127 := by
    unfold group
    generalize w.extractLsb' 0 7 = q
    revert q
    decide +kernel
  change immediate (sleb w ++ xs) = _
  unfold sleb
  simp only [List.cons_append,List.nil_append,immediate,if_neg this,long_word]

def instructions : Nat → Bytes → Option Code
  | _,[] => some []
  | 0,_::_ => none
  | n+1,b::bs => do
    let (op,rest) ← next? (b::bs)
    return op :: (← instructions n rest)

theorem parse_code (is : Code) {n : Nat} (h : is.length ≤ n) :
    instructions n (body is) = some is := by
  induction is generalizing n with
  | nil => cases n <;> rfl
  | cons a as ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      have next := next_ok a (body as)
      change instructions (n+1) (a.bytes ++ body as) = _
      cases eq : a.bytes ++ body as with
      | nil => rw [eq] at next; contradiction
      | cons b bs =>
        rw [eq] at next
        rw [instructions,next]
        simp [ih (Nat.le_of_succ_le_succ h)]

theorem code_length (is : Code) : is.length ≤ (body is).length := by
  induction is with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    have h : 0 < x.bytes.length := by cases x <;> exact Nat.succ_pos _
    change _ ≤ (x.bytes ++ body xs).length
    rw [List.length_cons,List.length_append]
    omega

end Expressions
