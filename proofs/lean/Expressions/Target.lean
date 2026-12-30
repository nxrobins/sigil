import Expressions.Contract

namespace Expressions

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

-- A straight-line fragment of WebAssembly. Short minus one is used
-- only for unary operations. Source literals use ten signed LEB groups.
inductive Ins where
  | imm (w : Word) | minus | add | sub | mul | band | bor | xor
deriving DecidableEq, Repr

abbrev Code := List Ins

def group (w : Word) (k : Nat) : Byte := 1#1 ++ w.extractLsb' k 7

def signGroup (w : Word) : Byte :=
  if w.extractLsb' 63 1 = 0 then 0 else 127

def sleb (w : Word) : Bytes :=
  [group w 0,group w 7,group w 14,group w 21,group w 28,
   group w 35,group w 42,group w 49,group w 56,signGroup w]

def Ins.bytes : Ins → Bytes
  | .imm w => 66 :: sleb w
  | .minus => [66,127]
  | .add => [124]
  | .sub => [125]
  | .mul => [126]
  | .band => [131]
  | .bor => [132]
  | .xor => [133]

def emit : Token → Code
  | .lit w => [.imm w]
  | .one .neg => [.minus,.mul]
  | .one .complement => [.minus,.xor]
  | .two .add => [.add]
  | .two .sub => [.sub]
  | .two .mul => [.mul]
  | .two .band => [.band]
  | .two .bor => [.bor]
  | .two .xor => [.xor]

def code (t : Term) : Code := t.tokens.flatMap emit
def body (is : Code) := is.flatMap Ins.bytes

def step : List Word → Ins → Option (List Word)
  | s,.imm w => some (w::s)
  | s,.minus => some ((-1)::s)
  | y::x::s,.add => some ((x+y)::s)
  | y::x::s,.sub => some ((x-y)::s)
  | y::x::s,.mul => some ((x*y)::s)
  | y::x::s,.band => some ((x &&& y)::s)
  | y::x::s,.bor => some ((x ||| y)::s)
  | y::x::s,.xor => some ((x ^^^ y)::s)
  | _,_ => none

def run (is : Code) (s : List Word) := is.foldlM step s

theorem sequence_code (a b : Code) (s : List Word) :
    run (a ++ b) s = (run a s).bind (run b) := List.foldlM_append

theorem unary (o : Unary) (x : Word) (s) :
    run (emit (.one o)) (x::s) = some (o.apply x::s) := by
  cases o with
  | neg =>
    change some ((x * (-1#64)) :: s) = some ((-x)::s)
    rw [BitVec.mul_neg,BitVec.mul_one]
  | complement =>
    change some ((x ^^^ BitVec.allOnes 64)::s) = some ((~~~x)::s)
    rw [BitVec.xor_allOnes]

theorem binary (o : Binary) (x y : Word) (s) :
    run (emit (.two o)) (y::x::s) = some (o.apply x y::s) := by
  cases o <;> rfl

theorem execute (t : Term) (s : List Word) : run (code t) s = some (t.value::s) := by
  induction t generalizing s with
  | const => rfl
  | unary o x ih =>
    have : code (.unary o x) = code x ++ emit (.one o) := by
      simp [code,Term.tokens]
    rw [this,sequence_code,ih]
    exact unary ..
  | binary o x y a b =>
    have : code (.binary o x y) = code x ++ code y ++ emit (.two o) := by
      simp [code,Term.tokens]
    rw [this,sequence_code,sequence_code,a]
    simp only [Option.bind_some,b]
    exact binary ..

-- An arbitrary surrounding value stack is preserved. No prefix can trap.
theorem prefix_safe {t : Term} {a b : Code} (cut : code t = a ++ b) (s) :
    ∃ u, run a s = some u ∧ run b u = some (t.value::s) := by
  have h := execute t s
  rw [cut,sequence_code] at h
  exact Option.bind_eq_some_iff.mp h

end Expressions
