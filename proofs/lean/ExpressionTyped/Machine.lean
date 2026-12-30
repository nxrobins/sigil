import ExpressionTyped.Programs

namespace ExpressionTyped
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase put finish Legal Protected Exit word base
  invalid assign Bin Sections)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

-- Only subexpressions occupy the temporary stack. Local reads use
-- the lexical key. A binding whose entire RHS is a local copies it.
def Expr.place (depth : Nat) : Expr → Nat
  | .get k _ => k.slot
  | _ => temp depth

def Expr.events (depth : Nat) (dst : Nat) : Expr → List Op
  | .num n => [.base (.lit dst (word n))]
  | .get .. => []
  | .bin op l r =>
    l.events (depth+1) (temp (depth+1)) ++ r.events (depth+2) (temp (depth+2)) ++
      [emitOp dst (l.place (depth+1)) (r.place (depth+2)) op]
  | .load p => p.events (depth+1) (temp (depth+1)) ++ [.base (.load dst (p.place (depth+1)))]
  | .alloc n => n.events (depth+1) (temp (depth+1)) ++ [.base (.alloc dst (n.place (depth+1)))]

def value (depth : Nat) (e : Expr) := e.events depth (temp depth)

def binding (x : Key) : Expr → List Op
  | .get y _ => [.base (.copy x.slot y.slot)]
  | e => e.events 0 x.slot

def Action.events : Action → List Op
  | .bind _ x e | .set x _ _ e => binding x e
  | .store p d => value 0 p ++ value 1 d ++ [.base (.store (p.place 0) (d.place 1))]

inductive Frame where
  | code (body : Body)
  | header (e : Expr) (body rest : Body)
deriving DecidableEq, Repr

abbrev Cursor := List Frame

inductive Control where
  | jump (next : Cursor)
  | ret (e : Expr)
  | branch (e : Expr) (yes no : Cursor)
  | loop (e : Expr) (yes no : Cursor)
  | invalid
deriving DecidableEq, Repr

def resume (k : Body) (tail : Cursor) : Cursor :=
  match k with
  | .stop [] => tail
  | _ => .code k :: tail

structure Script where
  actions : List Action
  exit : Control

def pending : Cursor → Script
  | [] => ⟨[],.invalid⟩
  | .code (.stop a)::tail => ⟨a,.jump tail⟩
  | .code (.ret a e)::_ => ⟨a,.ret e⟩
  | .code (.branch a e y n k)::tail =>
    ⟨a,.branch e (.code y :: resume k tail) (.code n :: resume k tail)⟩
  | .code (.loop a e b k)::tail => ⟨a,.jump (.header e b k :: tail)⟩
  | .header e b k::tail =>
    ⟨[],.loop e (.code b :: .header e b k :: tail) (.code k :: tail)⟩

def Control.events : Control → List Op
  | .ret e | .branch e .. => value 0 e
  | .loop e .. => value 0 e ++ [charge]
  | _ => []

def Script.events (p : Script) := p.actions.flatMap Action.events ++ p.exit.events

-- The named machine shares the guarded primitives and observable store
-- with AIR. Only its cursor selects code. The live payload is always zero.
structure Machine where
  cursor : Cursor
  state : State

def start (p : Program) (xs : Array UInt8) (b : Nat) : Machine :=
  ⟨[.code p.main],⟨.live 0,put (put (fun _ => none) Key.id_input_ptr.slot (word base))
    Key.id_input_len.slot (word xs.size),.start xs b⟩⟩

def choose (s : State) (e : Expr) (y n : Cursor) : Machine :=
  match s.regs (e.place 0) with
  | some v => ⟨if v = 0 then n else y,s⟩
  | none => ⟨[],invalid s⟩

def dispatch (s : State) (exit : Control) : Machine :=
  match s.phase with
  | .live _ =>
    match exit with
    | .jump k => ⟨k,s⟩
    | .ret e => ⟨[],finish s (.ret (e.place 0))⟩
    | .branch e y n | .loop e y n => choose s e y n
    | .invalid => ⟨[],invalid s⟩
  | _ => ⟨[],s⟩

def eval (s : State) (ops : List Op) := ops.foldl exec s

def step (u : Machine) : Machine :=
  let p := pending u.cursor
  dispatch (eval u.state p.events) p.exit

def runFor : Nat → Machine → Machine
  | 0,u => u
  | k+1,u => runFor k (step u)

def execute (t : Guest) (xs : Array UInt8) (b k : Nat) :=
  runFor k (start (program t) xs b)

def within (u : Machine) (i : Nat) :=
  eval u.state ((pending u.cursor).events.take i)

end ExpressionTyped
