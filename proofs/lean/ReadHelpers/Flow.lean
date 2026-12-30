import Std

namespace ReadHelpers

/-- Basic block locations use the function's index in the checked packet
    and the compiler's local block number. -/
abbrev Location := Nat × Nat
abbrev Trace := List Location

inductive Edge where
  | next (pc : Nat)
  | call (callee resumeAt : Nat)
  | branch (ifZero ifOne : Nat) (invalid : Option Nat := none)
  | ret
  | impossible
  deriving DecidableEq, Repr

abbrev Program (α : Type) := List (List (α × Edge))

structure Done (σ : Type) where
  state : σ
  blocks : Trace

/-- The interpreter consumes one unit per basic block, including
    returns. Call targets and continuations come from the checked graph.
    Bool represents a predicate or the two inhabited Try discriminants.
    An unsupported operation or failed assertion produces no execution. -/
inductive Tick (σ : Type) where
  | more (dest : Location) (stack : Trace) (result : σ)
  | done (result : σ)
  | fail

def advance {σ} (edge : Edge) (f : Nat) (stack : Trace) (flag : Bool) (r : σ) : Tick σ :=
  match edge with
  | .next pc => .more (f,pc) stack r
  | .call g pc => .more (g,0) ((f,pc)::stack) r
  | .branch n y _ => .more (f,if flag then y else n) stack r
  | .ret => match stack with
    | [] => .done r
    | go :: tail => .more go tail r
  | .impossible => .fail

def tick {α σ} (prog : Program α) (step : α → σ → Option (Bool × σ))
    (loc : Location) (stack : Trace) (s : σ) : Tick σ :=
  match prog[loc.1]?.bind (·[loc.2]?) with
  | none => .fail
  | some (op,edge) =>
    match step op s with
    | none => .fail
    | some (flag,r) => advance edge loc.1 stack flag r

def drive {α σ} (prog : Program α) (step : α → σ → Option (Bool × σ)) :
    Nat → Location → Trace → σ → Trace → Option (Done σ)
  | 0,_,_,_,_ => none
  | k+1,loc,stack,s,rev =>
    match tick prog step loc stack s with
    | .more pc frames r => drive prog step k pc frames r (loc::rev)
    | .done r => some ⟨r,(loc::rev).reverse⟩
    | .fail => none

def start {α σ} (p : Program α) (step : α → σ → Option (Bool × σ)) (initial : σ) (fuel : Nat) :=
  drive p step fuel (0,0) [] initial []

def atFn (f : Nat) (pcs : List Nat) : Trace := pcs.map (f,·)

end ReadHelpers
