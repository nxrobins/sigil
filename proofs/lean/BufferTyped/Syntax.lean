import BufferCore.Code

/- The local indices are fixed name tokens, independent of all AIR slots.
   The accepted syntax excludes shadowing and side effects in operands. -/
namespace BufferTyped
open BufferCore

inductive Expr where
  | var (x : Nat)
  | lit (w : Word)
  | bin (op : Bin) (l r : Expr)
deriving DecidableEq, Repr

inductive Mode where
  | bind | mut | set
deriving DecidableEq, Repr

inductive Action where
  | write (mode : Mode) (x : Nat) (e : Expr)
  | alloc (x : Nat) (size : Expr)
  | load (x : Nat) (ptr : Expr)
  | store (ptr data : Expr)
deriving DecidableEq, Repr

inductive Body where
  | stop (actions : List Action)
  | ret (actions : List Action) (value : Expr)
  | branch (actions : List Action) (test : Expr) (yes no rest : Body)
  | loop (actions : List Action) (test : Expr) (body rest : Body)
deriving DecidableEq, Repr

-- The literal, local and arithmetic forms are i64. Only the root of
-- a conditional or loop test can be a signed comparison.
abbrev Scope := List (Nat × Bool)

def Expr.ok (s : Scope) (flag : Bool) : Expr → Bool
  | .var x => !flag && s.any (·.1 == x)
  | .lit _ => !flag
  | .bin op l r => op.arith != flag && l.ok s false && r.ok s false

def fresh (s : Scope) (x : Nat) (mutable : Bool) : Option Scope := do
  guard (x < 17 && !s.any (·.1 == x))
  return (x,mutable)::s

def extend (s : Scope) : Action → Option Scope
  | .write mode x e => do
    guard (e.ok s false)
    match mode with
    | .bind => fresh s x false
    | .mut => fresh s x true
    | .set => do guard (s.contains (x,true)); return s
  | .load x e | .alloc x e => do guard (e.ok s false); fresh s x false
  | .store p v => do guard (p.ok s false && v.ok s false); return s

def Body.ok (s : Scope) (top : Bool) : Body → Bool
  | .stop a => !top && (a.foldlM extend s).isSome
  | .ret a x => top && ((a.foldlM extend s).any (x.ok · false))
  | .branch a x y n k => (a.foldlM extend s).any fun t =>
      x.ok t true && y.ok t false && n.ok t false && k.ok t top
  | .loop a x b k => (a.foldlM extend s).any fun t =>
      x.ok t true && b.ok t false && k.ok t top

def wellScoped (p : Body) := p.ok [(0,false),(1,false)] true

-- Recreate the ordered local refinement sidecars under literal guards.
-- The runtime evaluator never takes a sidecar as an assumption.
abbrev Facts := List (Nat × Nat × Word)

def refinePath (fs : Facts) (taken : Bool) : Expr → Facts
  | .bin op (.var x) (.lit v) =>
    let tag := if taken then op.tag else match op with
      | .lt => 16 | .le => 18 | .ge => 4 | _ => 0
    fs ++ [(x,tag,v)]
  | _ => fs

def Expr.words (fs : Facts) : Expr → List Nat
  | .var x =>
    let clauses := fs.filter (·.1 == x)
    [1,x,clauses.length] ++ clauses.flatMap fun c => [c.2.1,c.2.2.toNat]
  | .lit v => [0,v.toNat]
  | .bin op l r => op.tag :: (l.words fs ++ r.words fs)

def Action.words (fs : Facts) : Action → List Nat
  | .write mode x e =>
    let t := match mode with | .bind => 20 | .mut => 21 | .set => 22
    t :: x :: e.words fs
  | .alloc x e => 23 :: x :: e.words fs
  | .load x e => 24 :: x :: e.words fs
  | .store p v => 25 :: (p.words fs ++ v.words fs)

def Body.words (fs : Facts) : Body → List Nat
  | .stop a => a.flatMap (Action.words fs) ++ [29]
  | .ret a x => a.flatMap (Action.words fs) ++ [28] ++ x.words fs
  | .branch a x y n k => a.flatMap (Action.words fs) ++ [26] ++ x.words fs ++
      y.words (refinePath fs true x) ++ n.words (refinePath fs false x) ++ k.words fs
  | .loop a x b k => a.flatMap (Action.words fs) ++ [27] ++ x.words fs ++
      b.words fs ++ k.words fs

def encode (p : Body) : List Nat := [0x42545901,0,1] ++ p.words []

end BufferTyped
