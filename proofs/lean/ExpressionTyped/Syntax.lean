import ExpressionInterpreter.Joint

namespace ExpressionTyped
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase put finish Legal Protected Exit word base
  invalid assign Bin Sections)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

inductive Binary where
  | add | mul | lt | divS | sub | eq | gt | band | bor | shr | remS
deriving DecidableEq, Repr

def Binary.tag : Binary → Nat
  | .add => 2
  | .mul => 3
  | .lt => 4
  | .divS => 5
  | .sub => 12
  | .eq => 13
  | .gt => 18
  | .band => 20
  | .bor => 21
  | .shr => 22
  | .remS => 23

def Binary.type : Binary → Nat
  | .eq | .gt | .lt => 1
  | _ => 0

def emitOp (x y z : Nat) : Binary → Op
  | .add => .base (.bin .add x y z)
  | .mul => .base (.bin .mul x y z)
  | .lt => .base (.bin .lt x y z)
  | .divS => .extra .divS x y z
  | .sub => .base (.bin .sub x y z)
  | .eq => .extra .eq x y z
  | .gt => .extra .gt x y z
  | .band => .extra .band x y z
  | .bor => .extra .bor x y z
  | .shr => .extra .shr x y z
  | .remS => .extra .remS x y z

def compute (op : Binary) (x y : Word) : Option Word :=
  match op with
  | .add => some (Bin.eval x y .add)
  | .mul => some (Bin.eval x y .mul)
  | .lt => some (Bin.eval x y .lt)
  | .divS => Extra.eval x y .divS
  | .sub => some (Bin.eval x y .sub)
  | .eq => Extra.eval x y .eq
  | .gt => Extra.eval x y .gt
  | .band => Extra.eval x y .band
  | .bor => Extra.eval x y .bor
  | .shr => Extra.eval x y .shr
  | .remS => Extra.eval x y .remS

inductive Key where
  | id_input_ptr
  | id_input_len
  | id_buf
  | id_bad
  | id_stack
  | id_sp
  | id_i
  | id_tag
  | id_end
  | id_right
  | id_top
  | id_value
  | id_left
  | id_next
  | id_dest
  | id_answer
  | id_acc
  | id_start
  | id_height
  | id_pc
  | id_n
  | id_j
  | id_body
  | id_size
deriving DecidableEq, Repr

def Key.spell : Key → String
  | .id_input_ptr => "input_ptr"
  | .id_input_len => "input_len"
  | .id_buf => "buf"
  | .id_bad => "bad"
  | .id_stack => "stack"
  | .id_sp => "sp"
  | .id_i => "i"
  | .id_tag => "tag"
  | .id_end => "end"
  | .id_right => "right"
  | .id_top => "top"
  | .id_value => "value"
  | .id_left => "left"
  | .id_next => "next"
  | .id_dest => "dest"
  | .id_answer => "answer"
  | .id_acc => "acc"
  | .id_start => "start"
  | .id_height => "height"
  | .id_pc => "pc"
  | .id_n => "n"
  | .id_j => "j"
  | .id_body => "body"
  | .id_size => "size"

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
  let name := "tool::tool_main".toList.map Char.toNat
  [0x45585401,name.length] ++ name ++ Key.id_input_ptr.words ++ Key.id_input_len.words ++ header p.main ++ p.main.words

abbrev Scope := List (Key × Bool × Option Nat)

def integer (s : Scope) (main : Bool) : Expr → Bool
  | .num n => decide (n < 2^63)
  | .get x _ => s.any (·.1 == x)
  | .bin op l r => op.type == 0 && integer s main l && integer s main r
  | .load p | .alloc p => main && integer s main p

def test (s : Scope) : Expr → Bool
  | .bin op l r => op.type == 1 && integer s false l && integer s false r
  | _ => false

-- Assignment places can retain an integer literal type from inference.
-- Track its origin independently of the current word. A numeric binary
-- with two such operands inherits the left annotation.
def origin (s : Scope) : Expr → Option Nat
  | .num n => some n
  | .get x _ => (s.find? (·.1 == x)).bind (·.2.2)
  | .bin op l r => if op.type == 0 && (origin s r).isSome then origin s l else none
  | _ => none

def declare (s : Scope) : Action → Option Scope
  | .bind m x e => do
    guard (!s.any (·.1 == x) && integer s true e)
    return (x,m,origin s e) :: s
  | .set x init _ e => do
    guard (s.contains (x,true,init) && integer s true e)
    return s
  | .store p d => do
    guard (integer s false p && integer s true d)
    return s

def inScope (s : Scope) : Body → Bool
  | .stop a => (a.foldlM declare s).isSome
  | .ret a e => (a.foldlM declare s).any (fun u => integer u false e)
  | .branch a e y n k => (a.foldlM declare s).any fun u =>
      test u e && inScope u y && inScope u n && inScope u k
  | .loop a e b k => (a.foldlM declare s).any fun u =>
      test u e && inScope u b && inScope u k

def wellFormed (p : Program) :=
  p.main.returns &&
    inScope [(.id_input_ptr,false,none),(.id_input_len,false,none)] p.main

end ExpressionTyped
