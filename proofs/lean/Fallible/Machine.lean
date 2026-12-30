import Fallible.Code

namespace Fallible

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

-- Objects are immutable. A reference carries the offset of the actual
-- object and both of its fields. No raw pointers into private records can
-- be manufactured by the accepted programs.
inductive Value where
  | scalar (n : Nat)
  | ref (p t x : Nat)
  | fresh (p : Nat)
  deriving DecidableEq, Repr

def Value.word : Value → Nat
  | .scalar n => n
  | .ref p .. | .fresh p => p

abbrev Regs := Nat → Value

def assign (r : Regs) (i : Nat) (x : Value) : Regs :=
  fun j => if j = i then x else r j

def locals (vs : List Value) : Regs := fun i => vs[i]?.getD (.scalar 0)

def Bin.eval (x y : Nat) : Bin → Nat
  | .add => x + y
  | .mul => scaled x y
  | .sub => x - y
  | .lt => if x < y then 1 else 0
  | .gt => if x > y then 1 else 0
  | .eq => if x = y then 1 else 0

-- Requests expose the continuation, so interpretation of a block needs no
-- call-stack bound. A callee sees only its arguments and current bump offset.
inductive Request where
  | done (x : Value)
  | next (label : Nat) (r : Regs) (p : Nat)
  | event (e : Event) (rest : Request)
  | invoke (t : Target) (args : List Value) (p : Nat) (resume : Value → Nat → Request)
  | invalid

def finish (r : Regs) (p : Nat) : End → Request
  | .empty => .invalid
  | .ret x => .done (r x)
  | .jump i | .dispatch i _ => .next i r p
  | .branch c y n _ => .next (if (r c).word = 0 then n else y) r p

def operations (xs : Input) (last : End) : List Op → Regs → Nat → Request
  | [],r,p => finish r p last
  | op::rest,r,p =>
    let go := operations xs last rest
    let put := fun d v => go (assign r d (.scalar v)) p
    match op with
    | .lit d n => put d n
    | .bit d b => put d b.toNat
    | .bin b d x y => put d (b.eval (r x).word (r y).word)
    | .wrap d t v =>
      let tag := (r t).word
      let n := (r v).word
      .event (.pay .record) (.event (.record tag n)
        (go (assign r d (.ref p tag n)) (p+12)))
    | .call d t args => .event (.pay t.site)
        (.invoke t (args.map r) p fun v p' => go (assign r d v) p')
    | .propagate d s =>
      match r s with
      | .ref _ t v => .event (.tag t) (if t = 0 then .done (r s)
          else .event (.field v) (put d v))
      | _ => .invalid
    | .tag d s =>
      match r s with
      | .ref _ t _ => .event (.tag t) (put d t)
      | _ => .invalid
    | .field d s =>
      match r s with
      | .ref _ _ v => .event (.field v) (put d v)
      | _ => .invalid
    | .read d s =>
      let i := (r s).word - 1024
      if (r s).word < 1024 then .invalid else
        match xs[i]? with
        | some x => .event (.read i x.val) (put d x.val)
        | none => .invalid
    | .alloc d n =>
      if (r n).word = 1 then go (assign r d (.fresh p)) (p+1)
      else .invalid
    | .write dst v =>
      match r dst with
      | .fresh _ => .event (.emit (r v).word) (go r p)
      | _ => .invalid

structure Answer where
  events : Trace
  value : Value
  deriving DecidableEq, Repr

def prepend (q : Trace) (a : Option Answer) : Option Answer :=
  a.map fun x => ⟨q ++ x.events,x.value⟩

abbrev Calls := Target → List Value → Nat → Option Answer
abbrev Jump := Nat → Regs → Nat → Option Answer

def answerCall (p : Nat) (a : Option Answer) (k : Value → Nat → Option Answer) :=
  match a with
  | none => none
  | some v => prepend v.events (k v.value (p + size v.events))

def perform (call : Calls) (jump : Jump) : Request → Option Answer
  | .invalid => none
  | .done x => some ⟨[],x⟩
  | .next i r p => jump i r p
  | .event e rest => prepend [e] (perform call jump rest)
  | .invoke t args p k =>
    answerCall p (call t args p) fun v n => perform call jump (k v n)

def walk (xs : Input) (f : Function) (call : Calls) : Nat → Jump
  | 0 => fun _ _ _ => none
  | steps+1 => fun i r p =>
    match f.blocks.find? (fun b => b.label == i) with
    | none => none
    | some b => perform call (walk xs f call steps) (operations xs b.last b.ops r p)

def runFn (xs : Input) (f : Function) (call : Calls) (vs : List Value) (p : Nat) :=
  if vs.length = f.arity then walk xs f call f.blocks.length 0 (locals vs) p else none

def leaves (xs : Input) : Calls := fun t vs p =>
  runFn xs (body t) (fun _ _ _ => none) vs p

def helpers (xs : Input) : Calls := fun t vs p => runFn xs (body t) (leaves xs) vs p

def run (t : Tests) (xs : Input) :=
  runFn xs (entryFn t) (helpers xs) [.scalar 1024,.scalar xs.length] (1024 + xs.length)

theorem restored (r : Regs) (i j v) (h : i ≠ j) :
    assign r j v i = r i := by simp [assign,h]

theorem returned (c j t args p k a) (ok : c t args p = some (a : Answer)) :
    perform c j (.invoke t args p k) =
    prepend a.events (perform c j (k a.value (p + size a.events))) := by
  simp [perform,ok,answerCall]

end Fallible
