import CodecDecode.Evidence

namespace Codec.Typed
open Air

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

-- Names are lexical identifiers. Even numbers denote source locals,
-- odd numbers are expression stack positions in the typed evaluator.
inductive Key where
  | id_base64_char
  | id_v
  | id_tool_main
  | id_input_ptr
  | id_input_len
  | id_triples
  | id_rem
  | id_out_len
  | id_out_ptr
  | id_in_i
  | id_out_i
  | id_full_end
  | id_b0
  | id_b1
  | id_b2
  | id_q0
  | id_r0
  | id_q1
  | id_r1
  | id_q2
  | id_r2
  | id_v0
  | id_v1
  | id_v2
  | id_v3
  | id_symbol
  | id_x
  | id_out
  | id_i
  | id_j
  | id_carry
  | id_divisor
  | id_octet
  | id_high
  | id_residue
  | id_index_of
  | id_c
  | id_groups
  | id_err
  | id_a
  | id_b
  | id_d
  | id_used
  | id_y
  | id_word
  | id_first
  | id_pair
  | id_value_of
  | id_scale
  | id_next
deriving DecidableEq, Repr, BEq

def Key.spell : Key → String
  | .id_base64_char => "base64_char"
  | .id_v => "v"
  | .id_tool_main => "tool_main"
  | .id_input_ptr => "input_ptr"
  | .id_input_len => "input_len"
  | .id_triples => "triples"
  | .id_rem => "rem"
  | .id_out_len => "out_len"
  | .id_out_ptr => "out_ptr"
  | .id_in_i => "in_i"
  | .id_out_i => "out_i"
  | .id_full_end => "full_end"
  | .id_b0 => "b0"
  | .id_b1 => "b1"
  | .id_b2 => "b2"
  | .id_q0 => "q0"
  | .id_r0 => "r0"
  | .id_q1 => "q1"
  | .id_r1 => "r1"
  | .id_q2 => "q2"
  | .id_r2 => "r2"
  | .id_v0 => "v0"
  | .id_v1 => "v1"
  | .id_v2 => "v2"
  | .id_v3 => "v3"
  | .id_symbol => "symbol"
  | .id_x => "x"
  | .id_out => "out"
  | .id_i => "i"
  | .id_j => "j"
  | .id_carry => "carry"
  | .id_divisor => "divisor"
  | .id_octet => "octet"
  | .id_high => "high"
  | .id_residue => "residue"
  | .id_index_of => "index_of"
  | .id_c => "c"
  | .id_groups => "groups"
  | .id_err => "err"
  | .id_a => "a"
  | .id_b => "b"
  | .id_d => "d"
  | .id_used => "used"
  | .id_y => "y"
  | .id_word => "word"
  | .id_first => "first"
  | .id_pair => "pair"
  | .id_value_of => "value_of"
  | .id_scale => "scale"
  | .id_next => "next"

def Key.slot (x : Key) := x.ctorIdx * 2
def temp (depth : Nat) := depth*2+1

def Key.words (x : Key) : List Nat :=
  let name := x.spell.toList.map Char.toNat
  name.length :: name

abbrev Clauses := List (Nat × Nat)

inductive Expr where
  | num (n : Nat)
  | get (x : Key) (rules : Clauses)
  | bin (op : Binary) (l r : Expr)
  | load (p : Expr)
  | alloc (n : Expr)
  | call (arg : Expr)
deriving DecidableEq, Repr

inductive Action where
  | bind (mutable : Bool) (x : Key) (rhs : Expr)
  | set (x : Key) (initial : Option Nat) (rules : Clauses) (rhs : Expr)
  | store (ptr data : Expr)
deriving DecidableEq, Repr

-- Group successive non-control statements without moving them.
-- A continuation belongs to the surrounding scope.
inductive Body where
  | stop (a : List Action)
  | ret (a : List Action) (e : Expr)
  | branch (a : List Action) (e : Expr) (yes no rest : Body)
  | loop (a : List Action) (e : Expr) (body rest : Body)
deriving DecidableEq, Repr

structure Program where
  name : Key
  param : Key
  helper : Body
  main : Body
deriving DecidableEq, Repr

def localWords (x : Key) (fs : Clauses) :=
  1 :: (x.words ++ [fs.length] ++ fs.flatMap fun (a,b) => [a,b])

def Expr.words : Expr → List Nat
  | .num n => [0,0,n]
  | .get x fs => 0 :: localWords x fs
  | .bin op l r => [op.type,op.tag] ++ l.words ++ r.words
  | .load p => [0,6] ++ p.words
  | .alloc n => [0,14] ++ n.words
  | .call a => [0,19] ++ a.words

def Action.words : Action → List Nat
  | .bind m x e => [if m then 21 else 20] ++ x.words ++ e.words
  | .set x init fs e => [22] ++ (match init with | some n => [3,n] | none => [0]) ++
      localWords x fs ++ e.words
  | .store p d => [25,2,15] ++ p.words ++ d.words

def Body.returns : Body → Bool
  | .ret .. => true
  | .stop .. => false
  | .branch _ _ y n k => (y.returns && n.returns) || k.returns
  | .loop _ _ _ k => k.returns

def Body.count : Body → Nat
  | .ret a _ => a.length+1
  | .stop a => a.length
  | .branch a _ _ _ k | .loop a _ _ k => a.length+1+k.count

def header (b : Body) := [b.count,if b.returns then 1 else 0]

def Body.words : Body → List Nat
  | .stop a => a.flatMap Action.words
  | .ret a e => a.flatMap Action.words ++ [28] ++ e.words
  | .branch a e y n k => a.flatMap Action.words ++ [26] ++ e.words ++
      header y ++ y.words ++ header n ++ n.words ++ k.words
  | .loop a e b k => a.flatMap Action.words ++ [27] ++ e.words ++ header b ++ b.words ++ k.words

def encode (p : Program) :=
  [0x43445401] ++ p.name.words ++ p.param.words ++ header p.helper ++ p.helper.words ++
    Key.id_tool_main.words ++ Key.id_input_ptr.words ++ Key.id_input_len.words ++ header p.main ++ p.main.words

abbrev Scope := List (Key × Bool × Option Nat)

def integer (s : Scope) (main : Bool) : Expr → Bool
  | .num n => decide (n < 2^63)
  | .get x _ => s.any (·.1 == x)
  | .bin op l r => op.type == 0 && integer s main l && integer s main r
  | .load p | .alloc p | .call p => main && integer s main p

def test (s : Scope) : Expr → Bool
  | .bin op l r => op.type == 1 && integer s false l && integer s false r
  | _ => false

def declare (s : Scope) : Action → Option Scope
  | .bind m x e => do
    guard (!s.any (·.1 == x) && integer s true e)
    return (x,m,match e with | .num n => some n | _ => none) :: s
  | .set x init _ e => do
    guard (s.contains (x,true,init) && integer s true e)
    return s
  | .store p d => do
    guard (integer s false p && integer s true d)
    return s

def inScope (s : Scope) (main : Bool) : Body → Bool
  | .stop a => (main || a.isEmpty) && (a.foldlM declare s).isSome
  | .ret a e => (main || a.isEmpty) && (a.foldlM declare s).any (fun u => integer u false e)
  | .branch a e y n k => (main || a.isEmpty) && (a.foldlM declare s).any fun u =>
      test u e && inScope u main y && inScope u main n && inScope u main k
  | .loop a e b k => main && (a.foldlM declare s).any fun u =>
      test u e && inScope u main b && inScope u main k

def wellFormed (p : Program) :=
  p.helper.returns && p.main.returns && inScope [(p.param,false,none)] false p.helper &&
    inScope [(.id_input_ptr,false,none),(.id_input_len,false,none)] true p.main

end Codec.Typed
