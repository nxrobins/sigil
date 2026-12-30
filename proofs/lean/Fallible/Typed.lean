import Fallible.Contract

namespace Fallible

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

inductive Order where
  | libraryFirst | toolFirst
  deriving Repr, DecidableEq

-- Grammar of this typed fragment. Binders are x=0, a=1, b=2, high=3,
-- low=4, p=5, n=6, r=7, v=8, e=9, out=10. The only refinement lists
-- are [], [x ≥ 48] and [x ≥ 48, x ≤ 57].
structure Scan where
  lowCode : Nat
  highCode : Nat
  zero : Nat

def ascii : Scan := ⟨1,2,48⟩

def Scan.words (s : Scan) : List Nat :=
  [2,0, 1,22,5,1,0,0,0,48,
    1,20,9,0,0,s.lowCode,
    1,22,6,1,0,1,0,57,
    1,20,9,0,0,s.highCode,
    1,20,9,1,4,1,0,2,0,s.zero]

def idWords : List Nat := [1,0,1,20,1,wordId.localId,0]

-- The two immutable bindings have distinct lexical scopes. The
-- specialized identity is called only after both question marks.
def pairWords (radix : Nat) : List Nat :=
  [3,1,2, 3,
    21,3,10,8,2,1,1,0,
    21,4,10,8,2,1,2,0,
    20,9,1,2,3,8,1,1,3,0,0,radix,1,4,0]

def entryWords : List Nat :=
  [4,5,6, 1,22,5,1,6,0,0,2,
    1,20,3,1,5,0,0,4294967296,
    2,21,7,8,3,11,1,5,0,11,2,1,5,0,0,1,
    23,1,7,0,0,8,
    3,21,10,12,0,1,24,13,1,10,0,1,8,0,
    20,2,3,1,10,0,0,4294967296,0,1,
    1,9,1,20,3,1,5,0,0,4294967296]

def typedWords (o : Order) : List Nat :=
  let ordinary := ascii.words ++ pairWords 10 ++ entryWords
  [100,0,1] ++ match o with
    | .libraryFirst => [0,0,2,0] ++ idWords ++ [1,2,3] ++ ordinary
    | .toolFirst => [1,0,4] ++ ordinary ++ idWords ++ [0,5,1,0]

structure Attempt where
  trace : Trace
  result : Exit Nat Nat
  deriving DecidableEq, Repr

def Scan.run (s : Scan) (p x : Nat) : Attempt :=
  let r := if x < 48 then Exit.stop p s.lowCode else
    if x > 57 then .stop p s.highCode else .pass (x - s.zero)
  let v := match r with | .pass a | .stop _ a => a
  ⟨[.pay .digit,.pay .record,.record (r.tag (convention .result)) v],r⟩

theorem lexical (x : Nat) :
    (¬ x < 48 → 48 ≤ x) ∧ (¬ x < 48 → ¬ x > 57 → 48 ≤ x ∧ x ≤ 57 ∧ x - 48 < 10) := by
  omega

def Attempt.next (a : Attempt) (k : Nat → Attempt) : Attempt :=
  match a.result with
  | .stop p e => ⟨a.trace ++ [.tag 0],.stop p e⟩
  | .pass x =>
    let b := k x
    ⟨a.trace ++ [.tag 1,.field x] ++ b.trace,b.result⟩

theorem next_result (a k) : (Attempt.next a k).result =
    a.result.after (fun v => (k v).result) := by
  cases a with
  | mk t r => cases r <;> rfl

theorem first_error (t p e k) :
    Attempt.next ⟨t,.stop p e⟩ k = ⟨t ++ [.tag 0],.stop p e⟩ := rfl

-- The traces above describe resource obligations at the boundary between
-- expressions. Record addresses are relative to the first free byte.
def typedPair (s : Scan) (radix a b : Nat) : Attempt :=
  (s.run 0 a).next fun x =>
    (s.run 12 b).next fun y =>
      let n := (id x) * radix + y
      ⟨[.pay .identity,.pay .record,.record 1 n],.pass n⟩

def typedFinish (r : Exit Nat Nat) : Plan :=
  match r with
  | .pass x => ⟨[.tag 1,.field x,.emit x],[x % 256]⟩
  | .stop _ e => ⟨[.tag 0,.tag 0,.field e],[]⟩

def enter (a b : Nat) : Trace := [.read 0 a,.read 1 b,.pay .pair]

def Plan.prepend (q : Trace) (p : Plan) : Plan := ⟨q ++ p.trace,p.output⟩

def typedRun : Input → Plan
  | a::b::_ =>
    let r := typedPair ascii 10 a.val b.val
    (typedFinish r.result).prepend (enter a.val b.val ++ r.trace)
  | _ => ⟨[],[]⟩

def Route.exit : Route → Exit Nat Nat
  | .short => .pass 0
  | .first e => .stop 0 e
  | .second _ e => .stop 12 e
  | .both hi lo => .pass (hi * 10 + lo)

theorem pair_result (a b : Byte) (xs : Input) :
    (typedPair ascii 10 a.val b.val).result = (classify (a::b::xs)).exit := by
  simp only [typedPair,next_result,Scan.run,ascii,classify,decimal,errorCode]
  (repeat' split) <;> first | rfl | omega

theorem has_digits (a b : Byte) (xs : Input) : classify (a::b::xs) ≠ .short := by
  simp only [classify]
  (repeat' split) <;> simp

theorem typed_contract (xs : Input) : (typedRun xs).output = requested xs := by
  rw [answer]
  have smallValue := small xs
  match xs with
  | [] | [_] => rfl
  | a::b::tail =>
    simp only [typedRun,Plan.prepend,pair_result a b tail]
    have long := has_digits a b tail
    generalize classify (a::b::tail) = k at *
    cases k <;> simp [Route.valid,Route.payload,Route.exit,typedFinish] at *
    omega

end Fallible
