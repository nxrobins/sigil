import Fallible.Pair

namespace Fallible

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

inductive Version where
  | actual | aligned
  deriving DecidableEq

def tests : Version → Tests
  | .actual => emitted
  | .aligned => shadow

-- The contract's trace is independent of any block numbering. Preserve
-- both input loads even when conversion of the first digit fails.
def emitOn (v : Version) (k : Route) : Bool :=
  match k,v with
  | .short,_ => false
  | _,.actual => !k.valid
  | _,.aligned => k.valid

def terminal (v : Version) (k : Route) : Plan :=
  let tag := k.valid.toNat
  if emitOn v k then
    ⟨[.tag tag,.field k.payload,.emit k.payload],[k.payload % 256]⟩
  else ⟨[.tag tag,.tag tag,.field k.payload],[]⟩

def predict (v : Version) : Input → Plan
  | a::b::tail =>
    let k := classify (a::b::tail)
    (terminal v k).prepend (enter a.val b.val ++ work k)
  | _ => ⟨[],[]⟩

def encodeAnswer (xs : Input) (p : Plan) : Answer := ⟨p.trace,.scalar (packed xs p)⟩

def prep (xs : Input) (a b : Byte) :=
  let r := locals [.scalar 1024,.scalar xs.length]
  let r := assign (assign r 3 (.scalar 2)) 2 (.scalar 0)
  let r := assign (assign r 7 (.scalar a.val)) 10 (.scalar 1)
  assign (assign r 9 (.scalar 1025)) 8 (.scalar b.val)

def dispatch (t : Tests) (a b : Byte) (tail : Input) (x : Value) (p : Nat) :=
  let xs := a::b::tail
  walk xs (entryFn t) (helpers xs) 9 4 (assign (prep xs a b) 6 x) p

theorem start_pair (t : Tests) (a b : Byte) (tail : Input) :
    let xs := a::b::tail
    let p := 1024 + xs.length
    run t xs = prepend [.read 0 a.val] (prepend [.read 1 b.val] (prepend [.pay .pair]
      (answerCall p (helpers xs .pair [.scalar a.val,.scalar b.val] p) (dispatch t a b tail)))) := by
  rfl

theorem endWrite (xs : Input) (t : Tests) (r : Regs) (p : Nat) :
    walk xs (entryFn t) (helpers xs) 7 7 r p =
    some ⟨[.emit (r 11).word],.scalar (Bin.eval (Bin.eval p 4294967296 .mul) 1 .add)⟩ := by
  rfl

theorem endEmpty (xs : Input) (t : Tests) (r : Regs) (p : Nat) :
    walk xs (entryFn t) (helpers xs) 6 10 r p =
    some ⟨[],.scalar (Bin.eval (r 0).word 4294967296 .mul)⟩ := by
  rfl

def testRegs (r : Regs) (tag expected : Nat) :=
  let a := assign (assign r 12 (.scalar tag)) 13 (.scalar expected)
  assign a 14 (.scalar (if tag = expected then 1 else 0))

def secondTest (r : Regs) (tag expected : Nat) :=
  let a := assign (assign r 23 (.scalar tag)) 24 (.scalar expected)
  assign a 25 (.scalar (if tag = expected then 1 else 0))

theorem writeArm (v : Version) (a b : Byte) (tail : Input) (ptr p x : Nat) :
    let t := tests v
    dispatch t a b tail (.ref ptr t.yes x) p =
      some ⟨[.tag t.yes,.field x,.emit x],.scalar (scaled p 4294967296 + 1)⟩ := by
  let t := tests v
  let r := assign (prep (a::b::tail) a b) 6 (.ref ptr t.yes x)
  let f := assign (testRegs r t.yes t.yes) 11 (.scalar x)
  have step : dispatch t a b tail (.ref ptr t.yes x) p =
      prepend [.tag t.yes] (prepend [.field x] (walk (a::b::tail) (entryFn t)
        (helpers (a::b::tail)) 7 7 f p)) := by
    unfold t f r
    cases v <;> rfl
  dsimp only
  rw [step,endWrite]
  rfl

theorem emptyArm (v : Version) (a b : Byte) (tail : Input) (ptr p x : Nat) :
    let t := tests v
    dispatch t a b tail (.ref ptr t.no x) p =
      some ⟨[.tag t.no,.tag t.no,.field x],.scalar (scaled 1024 4294967296)⟩ := by
  let t := tests v
  let r := assign (prep (a::b::tail) a b) 6 (.ref ptr t.no x)
  let f := assign (secondTest (testRegs r t.no t.yes) t.no t.no) 22 (.scalar x)
  have step : dispatch t a b tail (.ref ptr t.no x) p =
      prepend [.tag t.no] (prepend [.tag t.no] (prepend [.field x] (walk (a::b::tail)
        (entryFn t) (helpers (a::b::tail)) 6 10 f p))) := by
    unfold t f r
    cases v <;> rfl
  dsimp only
  rw [step,endEmpty,show (f 0).word = 1024 from rfl]
  rfl

theorem dispatch_rule (v a b tail p next k) (h : k ≠ Route.short) :
    dispatch (tests v) a b tail (resultCell p k) next =
    some ⟨(terminal v k).trace,.scalar
      (if emitOn v k then scaled next 4294967296 + 1 else scaled 1024 4294967296)⟩ := by
  cases k with
  | short => contradiction
  | first x =>
    cases v
    · exact writeArm .actual a b tail p next x
    · exact emptyArm .aligned a b tail p next x
  | second _ x =>
    cases v
    · exact writeArm .actual a b tail (p+12) next x
    · exact emptyArm .aligned a b tail (p+12) next x
  | both x y =>
    cases v
    · exact emptyArm .actual a b tail (p+24) next (x*10+y)
    · exact writeArm .aligned a b tail (p+24) next (x*10+y)

end Fallible
