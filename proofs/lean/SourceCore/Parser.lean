import SourceCore.Lexer
import TypedCore.Syntax

namespace SourceCore
open TypedCore.Loop

/-- In this fragment the two parameter lists determine the entry
    signature, including the sole allowed effect annotation. -/
inductive Signature where
  | echo | scan
deriving DecidableEq, Repr

def Signature.ptr : Signature → String
  | .echo => "input_ptr"
  | .scan => "p"

def Signature.len : Signature → String
  | .echo => "input_len"
  | .scan => "n"

def Signature.marker : Signature → UInt8
  | .echo => 2
  | .scan => 0

structure Scope where
  sig : Signature
  index : Bool := false
  byte : Bool := false
deriving DecidableEq, Repr

structure UnitBody where
  sig : Signature
  body : Block
deriving DecidableEq, Repr

abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

def expect (s : String) : Tokens → Option Tokens
  | t :: ts => if t == ascii s then some ts else none
  | [] => none

def openFile : Reader Signature := fun ts => do
  let ts ← expect "module" ts
  let ts ← expect "tool" ts
  let ts ← expect ";" ts
  let ts ← expect "pub" ts
  let ts ← expect "fn" ts
  let ts ← expect "tool_main" ts
  let p :: ts ← expect "(" ts | none
  let sig ← if p == ascii "p" then some Signature.scan else
              if p == ascii "input_ptr" then some Signature.echo else none
  let ts ← expect ":" ts
  let ts ← expect "i64" ts
  let ts ← expect "," ts
  let ts ← expect sig.len ts
  let ts ← expect ":" ts
  let ts ← expect "i64" ts
  let ts ← expect ")" ts
  let ts ← expect "->" ts
  let ts ← expect "i64" ts
  let ts ← match sig with
    | .scan => some ts
    | .echo => do
      let ts ← expect "!" ts
      let ts ← expect "{" ts
      let ts ← expect "Alloc" ts
      expect "}" ts
  return (sig,← expect "{" ts)

def decimal (xs : Bytes) : Option Functional.Word := do
  guard (!xs.isEmpty && xs.length ≤ 19 && xs.all digit)
  guard (xs.length == 1 || xs.head? != some 48)
  let n := xs.foldl (fun v d => v * 10 + (d.toNat - 48)) 0
  guard (n < 2^63)
  return BitVec.ofNat 64 n

def atom (env : Scope) : Reader Expr
  | [] => none
  | x :: more => do
    if x == ascii env.sig.ptr then return (.ptr,more)
    if x == ascii env.sig.len then return (.len,more)
    if x == ascii "i" && env.index then return (.index,more)
    if x == ascii "b" && env.byte then return (.byte,more)
    return (.lit (← decimal x),more)

/-- Read one left-associative level. The right operand always comes
    from the next tighter level. Grouping is outside this grammar. -/
def chain (symbol : String) (op : Expr → Expr → Expr) (term : Reader Expr) :
    Nat → Expr → Reader Expr
  | 0, _, _ => none
  | k+1, x, ts => do
    match expect symbol ts with
    | none => return (x,ts)
    | some rhs =>
      let (y,rest) ← term rhs
      chain symbol op term k (op x y) rest

def product (env : Scope) : Reader Expr := fun ts => do
  let (v,rest) ← atom env ts
  chain "*" .times (atom env) 16 v rest

def sum (env : Scope) : Reader Expr := fun ts => do
  let (v,rest) ← product env ts
  chain "+" .plus (product env) 16 v rest

def operand (env : Scope) : Reader Operand := fun ts => do
  match expect "load8" ts with
  | some rest =>
    let (address,ts) ← sum env (← expect "(" rest)
    return (.load address,← expect ")" ts)
  | none =>
    let (e,ts) ← sum env ts
    return (.pure e,ts)

/-- Consume through one closing brace. Local names are visible only
    in their continuation. The only writable place is the index. -/
def statements : Nat → Scope → Reader Block
  | 0, _, _ | _, _, [] => none
  | k+1, env, token :: ts => do
    if token == ascii "}" then return (.stop,ts)
    if token == ascii "return" then
      let (v,ts) ← sum env ts
      let ts ← expect ";" ts
      return (.ret v,← expect "}" ts)
    if token == ascii "let" then
      match expect "mut" ts with
      | some rest =>
        guard (!env.index)
        let ts ← expect "i" rest
        let ts ← expect "=" ts
        let ts ← expect "0" ts
        let (body,ts) ← statements k {env with index := true} (← expect ";" ts)
        return (.bindIndex (.lit 0) body,ts)
      | none =>
        guard (!env.byte)
        let ts ← expect "b" ts
        let (v,ts) ← operand env (← expect "=" ts)
        let (body,ts) ← statements k {env with byte := true} (← expect ";" ts)
        return (.bindByte v body,ts)
    if token == ascii "i" then
      guard env.index
      let (rhs,ts) ← sum env (← expect "+=" ts)
      let (rest,ts) ← statements k env (← expect ";" ts)
      return (.assign (.plus .index rhs) rest,ts)
    if token == ascii "if" then
      let (lhs,ts) ← operand env ts
      let (rhs,ts) ← sum env (← expect "==" ts)
      let (yes,ts) ← statements k env (← expect "{" ts)
      let (rest,ts) ← statements k env ts
      return (.branch lhs rhs yes .stop rest,ts)
    if token == ascii "while" then
      let (lhs,ts) ← sum env ts
      let (rhs,ts) ← sum env (← expect "<" ts)
      let (body,ts) ← statements k env (← expect "{" ts)
      let (rest,ts) ← statements k env ts
      return (.loop lhs rhs body rest,ts)
    none

def parse (ts : Tokens) : Option UnitBody := do
  let (sig,ts) ← openFile ts
  let (body,[]) ← statements 32 {sig} ts | none
  guard body.returns
  return ⟨sig,body⟩

def elaborate (raw : Bytes) : Option UnitBody := lex raw >>= parse

end SourceCore
