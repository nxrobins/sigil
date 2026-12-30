import BufferTyped.Syntax
import BufferCore.Machine

namespace BufferTyped
open BufferCore

-- Only wellScoped programs are selected. Inactive names in this flat
-- environment can never be read before a new binding overwrites them.
abbrev Env := Nat → Word
def set (v : Env) (x : Nat) (value : Word) : Env := fun i => if i = x then value else v i

def Expr.eval (v : Env) : Expr → Word
  | .lit w => w
  | .var x => v x
  | .bin op l r => op.eval (l.eval v) (r.eval v)

inductive Frame where
  | code (b : Body)
  | header (test : Expr) (body rest : Body)
deriving DecidableEq, Repr

abbrev Cursor := List Frame

inductive Flow where
  | jump (next : Cursor)
  | ret (value : Expr)
  | branch (test : Expr) (yes no : Cursor)
  | loop (test : Expr) (body after : Cursor)
  | fault
deriving DecidableEq, Repr

def resume (k : Body) (tail : Cursor) : Cursor :=
  match k with
  | .stop [] => tail
  | _ => .code k :: tail

/-- Expose the next straight-line run of actions and its control step.
    A tail conditional has no extra empty continuation. Header evaluation
    is separate from entry so that back edges resume the test. -/
def pending : Cursor → List Action × Flow
  | [] => ([],.fault)
  | .code (.stop a)::tail => (a,.jump tail)
  | .code (.ret a e)::_ => (a,.ret e)
  | .code (.branch a e y n k)::tail =>
    (a,.branch e (.code y :: resume k tail) (.code n :: resume k tail))
  | .code (.loop a e b k)::tail => (a,.jump (.header e b k :: tail))
  | .header e b k::tail => ([],.loop e (.code b :: .header e b k :: tail) (.code k :: tail))

inductive Status where
  | live (pc : Cursor)
  | done (value : Word)
  | denied
  | fault
  | noSpace
deriving DecidableEq, Repr

structure Machine where
  status : Status
  locals : Env
  world : World

def initial (p : Body) (xs : Array UInt8) (b : Nat) : Machine :=
  ⟨.live [.code p],set (set (fun _ => 0) 0 (word base)) 1 (word xs.size),.start xs b⟩

def perform (s : Machine) (a : Action) : Machine :=
  match s.status with
  | .live _ =>
    let v := s.locals
    let w := s.world
    match a with
    | .write _ x e => {s with locals := set v x (e.eval v)}
    | .alloc x e =>
      let size := (e.eval v).toNat
      match w.heap.reserve size with
      | none => {s with status := .noSpace}
      | some h => {s with locals := set v x (word w.heap.top),world := w.grow size h}
    | .load x p =>
      let ptr := (p.eval v).toNat
      match w.heap.read ptr with
      | none => {s with status := .fault}
      | some u => {s with locals := set v x (word u.toNat),world := w.load ptr u}
    | .store p d =>
      let ptr := (p.eval v).toNat
      if w.heap.writable ptr then
        {s with world := w.store ptr (UInt8.ofNat (d.eval v).toNat)}
      else {s with status := .fault}
  | _ => s

def dispatch (s : Machine) (e : Flow) : Machine :=
  match s.status with
  | .live _ =>
    let v := s.locals
    let w := s.world
    match e with
    | .jump k => {s with status := .live k}
    | .ret x => {s with status := .done (x.eval v),world := w.send (x.eval v)}
    | .branch x y n => {s with status := .live (if x.eval v = 0 then n else y)}
    | .loop x y n =>
      if w.fuel = 0 then {s with status := .denied,world := w.refuse}
      else {s with status := .live (if x.eval v = 0 then n else y),world := w.pay}
    | .fault => {s with status := .fault}
  | _ => s

def tick (s : Machine) : Machine :=
  match s.status with
  | .live c => let (a,e) := pending c; dispatch (a.foldl perform s) e
  | _ => s

def partialTick (s : Machine) (n : Nat) : Machine :=
  match s.status with
  | .live c => ((pending c).1.take n).foldl perform s
  | _ => s

def walk : Nat → Machine → Machine
  | 0,s => s
  | k+1,s => walk k (tick s)

def execute (p : Body) (xs : Array UInt8) (b k : Nat) := walk k (initial p xs b)

end BufferTyped
