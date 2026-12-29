import ActorTransfer.Image

namespace ActorTransfer
open ActorCounter

/-- Init has no imports and can only perform a single word store to
    the worker cell. Any other effect is outside the replay profile. -/
structure Init where
  reg : Nat → Nat
  stk : List Nat
  writes : List (Nat × Nat)

def initStep (m : Init) (op : Instr) : Option Init :=
  match op, m.stk with
  | .get i, _ => some {m with stk := m.reg i :: m.stk}
  | .set i, v::vs => some {m with reg := fun j => if i = j then v else m.reg j, stk := vs}
  | .word w, _ => some {m with stk := w::m.stk}
  | .store n, v::p::vs =>
    if p+n = childBase then some {m with writes := (p+n,v)::m.writes,stk := vs} else none
  | _, _ => none

def replayInit (handle : Nat) (ops : List Instr) : Option Nat := do
  let init : Init := ⟨fun i => if i = 0 then childBase else if i = 1 then handle else 0,[],[]⟩
  let out ← ops.foldlM initStep init
  guard out.stk.isEmpty
  let [(p,v)] := out.writes | none
  guard (p = childBase)
  return v

theorem reset_only (h) : replayInit h initCode = some 0 := by rfl

theorem no_spawn_replay (h) : replayInit h setup = none := by rfl

inductive Action where
  | split (id amount : Nat) (a : Ledger)
  | moved (id : Nat) (a : Ledger)
  | init (id : Nat)
  | queue (expected steps : Nat)
  | request (x y balance : Nat)
  | reply (count balance : Nat)
  | charge (left : Nat)
  | reserve (p size : Nat)
  | write (p value : Nat)
  deriving DecidableEq, Repr

structure Parent where
  locals : List Nat
  stk : List Nat
  scratch : List (Nat × Nat)
  cursor : Nat
  ledger : Ledger
  parent : Nat
  child : Nat
  count : Nat
  backlog : List Job
  rev : List Action
  deriving Repr, DecidableEq

def initial : Parent :=
  ⟨base :: List.replicate 30 0,[],[],base+8,seeded 192,192,0,0,[],[]⟩

def Parent.record (m : Parent) (event : Action) := {m with rev := event :: m.rev}
def Parent.push (m : Parent) (v : Nat) := {m with stk := v :: m.stk}

def packet (m : Parent) (dst id p len : Nat) : Option (Nat × Nat) := do
  guard (dst = 2 && id = tickId && len = 16 && m.ledger.moved)
  let x ← m.scratch.lookup p
  let y ← m.scratch.lookup (p+8)
  parse (pack x y)

/-- Interior calls take the remaining balance. A send snapshots the
    payload without running the target. Only this fixed Start may spawn. -/
def call (m : Parent) (op : Instr) : Option Parent := do
  match op, m.stk with
  | .split, k::id::vs =>
    guard (id = 0 && k < 9223372036854775808)
    let a ← splitOff m.ledger k
    return Parent.record {m with ledger := a,stk := 1::vs} (.split id k a)
  | .debit, 1::vs =>
    guard (0 < m.parent)
    return Parent.record {m with parent := m.parent-1,stk := vs} (.charge (m.parent-1))
  | .alloc, n::vs =>
    guard (n % 8 = 0 && m.cursor+n ≤ childBase)
    return Parent.record {m with cursor := m.cursor+n,stk := m.cursor::vs} (.reserve m.cursor n)
  | .spawn, 2::handle::0::ptr::ty::vs =>
    guard (ty = workerId && ptr = m.cursor)
    let a ← give m.ledger handle
    let budget ← a.shard
    let m' := Parent.record {m with ledger := a,child := budget} (.moved handle a)
    let w ← replayInit handle initCode
    return Parent.record {m' with count := w,stk := 2::vs} (.init handle)
  | .send, len::p::id::dst::vs =>
    let (x,y) ← packet m dst id p len
    guard (m.backlog.length < 65536)
    return Parent.record {m with backlog := m.backlog ++ [⟨true,x,y⟩],stk := vs} (.queue x y)
  | .ask, 5::len::p::id::dst::vs =>
    guard (mayWait .main .worker)
    let (x,y) ← packet m dst id p len
    let m' := m.record (.request x y m.child)
    let r ← tick x y m.count m.child
    let .value w := r.result | none
    return Parent.record {m' with count := r.count,child := r.fuel,stk := w::vs} (.reply w r.fuel)
  | _, _ => none

def instr (m : Parent) (op : Instr) : Option Parent := do
  match op, m.stk with
  | .get i, _ => return m.push (← m.locals[i]?)
  | .set i, v::vs =>
    guard (i < m.locals.length)
    return {m with locals := m.locals.set i v,stk := vs}
  | .lit v, _ | .word v, _ => return m.push v
  | .actorType, _ => return m.push workerId
  | .handler, _ => return m.push tickId
  | .rootId, p::vs =>
    guard (p = base)
    return {m with stk := 0::vs}
  | .store off, v::ptr::vs =>
    let p := ptr + off
    guard (base+8 ≤ p && p % 8 = 0 && p+8 ≤ m.cursor && m.cursor ≤ childBase)
    return Parent.record {m with scratch := (p,v)::m.scratch,stk := vs} (.write p v)
  | .negative, 0::n::vs =>
    guard (n < 9223372036854775808)
    return {m with stk := vs}
  | .ne, b::a::vs => return {m with stk := bit (a != b)::vs}
  | .trapIf _, 0::vs => return {m with stk := vs}
  | _, _ => call m op

def launch := startCode.foldlM instr initial

end ActorTransfer
