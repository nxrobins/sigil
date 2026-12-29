import Expressions.Decode

namespace Expressions

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

-- Version one. Type vector [() -> i64], function 0 of type 0,
-- export "eval" as function 0, then the code section id.
def declarations : Bytes :=
  [0,97,115,109,1,0,0,0, 1,5,1,96,0,1,126, 3,2,1,0,
    7,8,1,4,101,118,97,108,0,0, 10]

def low (n : Nat) : Byte := BitVec.ofNat 8 (128 + n%128)
def high (n : Nat) : Byte := BitVec.ofNat 8 (n/128)

def ulen (x y : Byte) := x.toNat % 128 + 128 * y.toNat

theorem width {n : Nat} (h : n < 16384) :
    128 ≤ (low n).toNat ∧ (high n).toNat < 128 ∧ ulen (low n) (high n) = n := by
  simp only [ulen,low,high,BitVec.toNat_ofNat]
  omega

def frame (bs : Bytes) : Bytes :=
  let k := bs.length+2
  declarations ++ [low (k+3),high (k+3),1,low k,high k,0] ++ bs ++ [11]

def image (is : Code) := frame (body is)

def unframe (raw : Bytes) : Option Bytes := do
  guard (raw.take declarations.length = declarations)
  let a::b::count::c::d::locals::data := raw.drop declarations.length | none
  guard (128 ≤ a.toNat ∧ b.toNat < 128 ∧ 128 ≤ c.toNat ∧ d.toNat < 128)
  guard (count = 1 ∧ locals = 0 ∧ data.getLast? = some 11)
  guard (ulen a b = data.length + 4 ∧ ulen c d = data.length + 1)
  return data.dropLast

theorem framed (bs : Bytes) (h : bs.length + 5 < 16384) :
    unframe (frame bs) = some bs := by
  obtain ⟨a,b,h1⟩ := width h
  obtain ⟨c,d,h2⟩ := width (n := bs.length + 2) (by omega)
  simp only [unframe,frame,List.append_assoc,List.take_left,List.drop_left,
    List.cons_append,List.nil_append]
  simp [guard,a,b,c,d,h1,h2]

-- Recheck the complete byte string, including every LEB continuation
-- and sign bit. Neither the raw instruction scan nor unframing suffices.
def decode (raw : Bytes) : Option Code := do
  let bs ← unframe raw
  let ops ← instructions bs.length bs
  guard (image ops = raw)
  return ops

theorem module_bytes (is : Code) (small : (body is).length + 5 < 16384) :
    decode (image is) = some is := by
  have h : unframe (image is) = some (body is) := framed _ small
  unfold decode
  rw [h]
  simp only [Option.bind_eq_bind,Option.bind_some,parse_code is (code_length is)]
  simp [guard]

theorem identity {raw is} (ok : decode raw = some is) :
    image is = raw := by
  simp only [decode,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨bs,_,ops,_,last⟩ := ok
  by_cases h : image ops = raw
  · simp [guard,h] at last
    cases last
    exact h
  simp [guard,h,failure] at last

theorem framed_length (bs : Bytes) : (frame bs).length = bs.length + 37 := by
  have h : declarations.length = 30 := rfl
  simp [frame,h]
  omega

theorem no_error_module : decode bad = none := by decide +kernel

end Expressions
