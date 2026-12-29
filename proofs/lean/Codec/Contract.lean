import Std

/- Independent contract for standard padded Base64, RFC 4648 §§3–4.
   The relation is defined by a literal alphabet and arithmetic on a
   single unsigned 24-bit word. It has no dependency on either decoder. -/
namespace Codec

abbrev Byte := Fin 256
abbrev Bytes := List Byte

def alphabet : Bytes := [
  65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,
  81,82,83,84,85,86,87,88,89,90,97,98,99,100,101,102,
  103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,
  119,120,121,122,48,49,50,51,52,53,54,55,56,57,43,47]

def digit (i : Nat) : Byte := alphabet[i]?.getD 0

def group (a b c : Byte) : Nat := a.val * 65536 + b.val * 256 + c.val

def first (n : Nat) := digit (n / 262144)
def second (n : Nat) := digit ((n / 4096) % 64)
def third (n : Nat) := digit ((n / 64) % 64)
def fourth (n : Nat) := digit (n % 64)

def one (a : Byte) : Bytes :=
  let n := group a 0 0
  [first n,second n,61,61]

def two (a b : Byte) : Bytes :=
  let n := group a b 0
  [first n,second n,third n,61]

def three (a b c : Byte) : Bytes :=
  let n := group a b c
  [first n,second n,third n,fourth n]

def format : Bytes → Bytes
  | [] => []
  | [a] => one a
  | [a,b] => two a b
  | a::b::c::tail => three a b c ++ format tail

def Canonical (src : Bytes) : Prop := ∃ payload, format payload = src

def Decodes (src : Bytes) (result : Option Bytes) : Prop :=
  match result with
  | none => ¬Canonical src
  | some payload => format payload = src

-- Tagged decoder results distinguish valid empty payload from malformed
-- input. Fuel refusal and host failure have no such result.
def tag : Option Bytes → Bytes
  | none => [1]
  | some payload => 0 :: payload

theorem tagged {a b} : tag a = tag b ↔ a = b := by
  cases a <;> cases b <;> simp [tag]

theorem length (xs : Bytes) : (format xs).length = ((xs.length+2)/3)*4 := by
  match xs with
  | [] => rfl
  | [_] => simp [format,one]
  | [_,_] => simp [format,two]
  | a::b::c::tail =>
    simp only [format,List.length_append,three,List.length_cons,List.length_nil,length tail]
    omega

theorem width (xs : Bytes) (h : xs.length ≤ 4096) : (format xs).length ≤ 5464 := by
  rw [length]; omega

theorem shape (xs : Bytes) : (format xs).length / 4 * 4 = (format xs).length ∧
    xs.length ≤ (format xs).length/4*3 := by
  rw [length]; omega

-- Use the group decomposition only as a theorem. This is the bridge
-- to the quotient and residue operations in the block encoder.
theorem split (a b c : Byte) :
    first (group a b c) = digit (a.val/4) ∧
    second (group a b c) = digit (a.val%4*16 + b.val/16) ∧
    third (group a b c) = digit (b.val%16*4 + c.val/64) ∧
    fourth (group a b c) = digit (c.val%64) := by
  unfold first second third fourth group
  refine ⟨congrArg digit ?_,congrArg digit ?_,congrArg digit ?_,congrArg digit ?_⟩ <;> omega

theorem one_eq (a : Byte) : one a = [digit (a.val/4), digit (a.val%4*16),61,61] := by
  simp [one,(split a 0 0).1,(split a 0 0).2.1]

theorem two_eq (a b : Byte) : two a b =
    [digit (a.val/4), digit (a.val%4*16+b.val/16),digit (b.val%16*4),61] := by
  simp [two,(split a b 0).1,(split a b 0).2.1,(split a b 0).2.2.1]

theorem three_eq (a b c : Byte) : three a b c =
    [digit (a.val/4), digit (a.val%4*16+b.val/16),digit (b.val%16*4+c.val/64),
     digit (c.val%64)] := by
  obtain ⟨x,y,z,w⟩ := split a b c
  simp only [three,x,y,z,w]

end Codec
