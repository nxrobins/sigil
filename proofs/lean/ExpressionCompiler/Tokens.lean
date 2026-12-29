import ExpressionCompiler.Path

namespace ExpressionCompiler
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase start assign finish Legal Protected Exit word base)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

-- Describe each source step without assuming a successful parse.
inductive BadHead : Bytes → Prop where
  | short (xs : Bytes) (lt : xs.length < 8) : BadHead (0 :: xs)
  | unknown (x : Byte) (xs : Bytes) (gt : 8 < x.toNat) : BadHead (x :: xs)

theorem little8 (a b c d e f g h : Byte) :
    little (word8 a b c d e f g h) = [a,b,c,d,e,f,g,h] := by
  simp only [little,octet,word8]
  repeat' first
    | rw [BitVec.extractLsb'_append_eq_right]
    | rw [BitVec.extractLsb'_append_eq_of_le (by decide)]

  rw [show 56-8-8-8-8-8-8-8 = 0 from rfl, BitVec.extractLsb'_eq_self]

theorem classify (x : Byte) (xs : Bytes) :
    BadHead (x::xs) ∨ ∃ t : Token, ∃ tail, x::xs = t.bytes ++ tail := by
  by_cases gt : 8 < x.toNat
  · exact .inl (.unknown x xs gt)
  have cases9 : x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = 2 ∨ x.toNat = 3 ∨
      x.toNat = 4 ∨ x.toNat = 5 ∨ x.toNat = 6 ∨ x.toNat = 7 ∨ x.toNat = 8 := by omega
  rw [←show BitVec.ofNat 8 x.toNat = x from BitVec.ofNat_toNat ..]
  rcases cases9 with e|e|e|e|e|e|e|e|e <;> rw [e]
  · match xs with
    | a::b::c::d::u::f::g::h::tail =>
      refine .inr ⟨.lit (word8 a b c d u f g h),tail,?_⟩
      rw [Token.bytes,little8]
      rfl
    | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] |
      [_,_,_,_,_,_] | [_,_,_,_,_,_,_] => exact .inl (.short _ (by simp))
  · exact .inr ⟨.one .neg,xs,rfl⟩
  · exact .inr ⟨.one .complement,xs,rfl⟩
  · exact .inr ⟨.two .add,xs,rfl⟩
  · exact .inr ⟨.two .sub,xs,rfl⟩
  · exact .inr ⟨.two .mul,xs,rfl⟩
  · exact .inr ⟨.two .band,xs,rfl⟩
  · exact .inr ⟨.two .bor,xs,rfl⟩
  · exact .inr ⟨.two .xor,xs,rfl⟩

theorem broken {a} (bad : BadHead a) : head? a = none := by
  cases bad with
  | short xs lt =>
    match xs with
    | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] |
      [_,_,_,_,_,_] | [_,_,_,_,_,_,_] => rfl
    | _::_::_::_::_::_::_::_::_ => simp only [List.length_cons] at lt;omega
  | unknown x xs gt =>
    obtain ⟨n,eq⟩ : ∃ n, x.toNat = n+9 := ⟨x.toNat-9,by omega⟩
    unfold head?
    dsimp only
    rw [eq]
    rfl

end ExpressionCompiler
