import Std

namespace Expressions

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

abbrev Byte := BitVec 8
abbrev Bytes := List Byte
abbrev Word := BitVec 64

inductive Unary where
  | neg | complement
deriving DecidableEq, Repr

inductive Binary where
  | add | sub | mul | band | bor | xor
deriving DecidableEq, Repr

inductive Term where
  | const (value : Word)
  | unary (op : Unary) (arg : Term)
  | binary (op : Binary) (lhs rhs : Term)
deriving DecidableEq, Repr

def Unary.apply : Unary → Word → Word
  | .neg,x => -x
  | .complement,x => ~~~x

def Binary.apply : Binary → Word → Word → Word
  | .add,x,y => x + y
  | .sub,x,y => x - y
  | .mul,x,y => x * y
  | .band,x,y => x &&& y
  | .bor,x,y => x ||| y
  | .xor,x,y => x ^^^ y

def Term.value : Term → Word
  | .const w => w
  | .unary op t => op.apply t.value
  | .binary op a b => op.apply a.value b.value

-- The contract uses Lean's signed decimal representation.
def line (w : Word) : Bytes :=
  (toString w.toInt ++ "\n").toUTF8.data.toList.map UInt8.toBitVec

inductive Token where
  | lit (value : Word)
  | one (op : Unary)
  | two (op : Binary)
deriving DecidableEq, Repr

def Term.tokens : Term → List Token
  | .const w => [.lit w]
  | .unary op t => t.tokens ++ [.one op]
  | .binary op a b => a.tokens ++ b.tokens ++ [.two op]

def octet (w : Word) (i : Nat) : Byte := w.extractLsb' i 8
def little (w : Word) : Bytes :=
  [octet w 0,octet w 8,octet w 16,octet w 24,octet w 32,octet w 40,octet w 48,octet w 56]

def Token.bytes : Token → Bytes
  | .lit w => 0 :: little w
  | .one .neg => [1]
  | .one .complement => [2]
  | .two .add => [3]
  | .two .sub => [4]
  | .two .mul => [5]
  | .two .band => [6]
  | .two .bor => [7]
  | .two .xor => [8]

def source (t : Term) : Bytes := t.tokens.flatMap Token.bytes

def WellFormed (xs : Bytes) := ∃ t, source t = xs

def bad : Bytes := [1]

def bound := 4096

-- Complete consumption and a single root are part of the contract.
def Answer (xs ys : Bytes) :=
  (∃ t, source t = xs ∧ ys = line t.value) ∨ (¬WellFormed xs ∧ ys = bad)

end Expressions
