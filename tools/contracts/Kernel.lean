import Std

/- First-order core. All expressions are closed over a valuation before execution.
   Tests yield 0 or 1. A direct call sequences the actual arguments before its
   checked precondition and its capture-free instantiated body. -/
namespace Contracts
def Fits (x : Int) : Prop := -9223372036854775808 ≤ x ∧ x ≤ 9223372036854775807

inductive Op where
  | plus | minus | times | lt | eq | both | either

def applyOp : Op → Int → Int → Int
  | .plus, x, y => x + y
  | .minus, x, y => x - y
  | .times, x, y => x * y
  | .lt, x, y => if x < y then 1 else 0
  | .eq, x, y => if x = y then 1 else 0
  | .both, x, y => if x = 1 ∧ y = 1 then 1 else 0
  | .either, x, y => if x = 1 ∨ y = 1 then 1 else 0

inductive Expr where
  | num (n : Int)
  | bin (op : Op) (left right : Expr)
  | choose (test yes no : Expr)
  | check (test body : Expr)
  | arg (actual rest : Expr)

open Expr

/-- Mathematical meaning. Side conditions are obligations of the implementation. -/
def value : Expr → Int
  | .num x => x
  | .bin op x y => applyOp op (value x) (value y)
  | .choose c t f => if value c = 1 then value t else value f
  | .check _ b | .arg _ b => value b

/-- Generate every reached range and call obligation, including unused arguments. -/
def safe : Expr → Prop
  | .num x => Fits x
  | .bin op x y => safe x ∧ safe y ∧ Fits (applyOp op (value x) (value y))
  | .choose c t f => safe c ∧ (value c = 1 → safe t) ∧ (value c ≠ 1 → safe f)
  | .check c b => safe c ∧ value c = 1 ∧ safe b
  | .arg a b => safe a ∧ safe b

def checked (x : Int) : Option Int :=
  if -9223372036854775808 ≤ x ∧ x ≤ 9223372036854775807 then some x else none

/-- The fallible evaluator enforces signed word bounds on each operation. -/
def run : Expr → Option Int
  | .num x => checked x
  | .bin op x y => do
    let a ← run x
    let b ← run y
    checked (applyOp op a b)
  | .choose c t f => do
    let v ← run c
    if v = 1 then run t else run f
  | .check c b => do
    let v ← run c
    if v = 1 then run b else none
  | .arg a b => do
    let _ ← run a
    run b

theorem checked_ok {v : Int} (h : Fits v) : checked v = some v := if_pos h

theorem safe_run (e : Expr) (h : safe e) : run e = some (value e) := by
  induction e with
  | num x => exact checked_ok h
  | bin op x y ihx ihy =>
    obtain ⟨a,b,c⟩ := h
    simp [run,ihx a,ihy b,value,checked_ok c]
  | choose c t f hc ht hf =>
    obtain ⟨a,b,d⟩ := h
    by_cases k : value c = 1
    · simp [run,hc a,k,value,ht (b k)]
    · simp [run,hc a,k,value,hf (d k)]
  | check c b hc hb =>
    obtain ⟨a,k,d⟩ := h
    simp [run,hc a,k,value,hb d]
  | arg a b ha hb => simp [run,ha h.1,hb h.2,value]

def VC (body : Expr) (post : Int → Expr) : Prop :=
  safe body ∧ value (post (value body)) = 1

def Correct (body : Expr) (post : Int → Expr) : Prop :=
  ∃ r, run body = some r ∧ value (post r) = 1

theorem sound {body : Expr} {post : Int → Expr} (h : VC body post) :
    Correct body post :=
  ⟨value body, safe_run body h.1, h.2⟩

end Contracts

namespace Contracts

/-- Specifications are mathematical folds. Their fields take length, key,
    processed length, previous accumulator and (except finish) current byte. -/
abbrev Step := Int → Int → Int → Int → Int → Expr

structure Fold where
  stop : Step
  hit : Step
  next : Step
  finish : Int → Int → Int → Int → Expr

inductive Bound where
  | count | bytes | sum | signedSum

def Inv (k : Bound) (i a : Int) : Prop :=
  match k with
  | .count => 0 ≤ a ∧ a ≤ i
  | .bytes => 0 ≤ a ∧ a ≤ 255
  | .sum => 0 ≤ a ∧ a ≤ 255*i
  | .signedSum => -(255*i) ≤ a ∧ a ≤ 255*i

def Output (packed : Bool) (n v : Int) : Prop :=
  Fits v ∧ (packed = true → 0 ≤ v ∧ v ≤ n)

def Agrees (e ref : Expr) : Prop := safe e ∧ value e = value ref

/-- This form deliberately separates the hit and miss obligations.
    An unselected branch need not be safe on an impossible path. -/
structure ScanVC (p s : Fold) (inv : Bound) (packed : Bool) : Prop where
  step : ∀ n k i a b : Int, 0 ≤ i → i < n → n ≤ 4096 →
    0 ≤ k → k ≤ 255 → 0 ≤ b → b ≤ 255 → Inv inv i a →
    Agrees (p.stop n k i a b) (s.stop n k i a b) ∧
    (value (s.stop n k i a b) = 1 →
      Agrees (p.hit n k i a b) (s.hit n k i a b) ∧
      Output packed n (value (s.hit n k i a b))) ∧
    (value (s.stop n k i a b) ≠ 1 →
      Agrees (p.next n k i a b) (s.next n k i a b) ∧
      Inv inv (i+1) (value (s.next n k i a b)))
  done : ∀ n k a : Int, 0 ≤ n → n ≤ 4096 → 0 ≤ k → k ≤ 255 → Inv inv n a →
    Agrees (p.finish n k n a) (s.finish n k n a) ∧
    Output packed n (value (s.finish n k n a))

theorem matched {e ref : Expr} (h : Agrees e ref) : run e = some (value ref) :=
  (safe_run e h.1).trans (congrArg some h.2)

/-- Debit events occur at the group-entry index, including the final
    no-match check. The fold's return value does not depend on grouping. -/
structure Answer where
  result : Int
  debits : List Nat

def charged (pay : Bool) (i : Nat) (r : Answer) : Answer :=
  if pay then { r with debits := i :: r.debits } else r

def meaning (s : Fold) (pair : Bool) (n k : Int) (i : Nat) (a : Int)
    (pay : Bool) : List UInt8 → Answer
  | [] => ⟨value (s.finish n k i a), [i]⟩
  | x :: xs =>
    let b : Int := x.toNat
    charged pay i (if value (s.stop n k i a b) = 1 then
      ⟨value (s.hit n k i a b), []⟩
    else meaning s pair n k (i+1) (value (s.next n k i a b)) (!(pair && pay)) xs)

theorem same_result (s : Fold) (l r : Bool) (n k : Int) (xs : List UInt8)
    (i : Nat) (a : Int) (p q : Bool) :
    (meaning s l n k i a p xs).result = (meaning s r n k i a q xs).result := by
  induction xs generalizing i a p q with
  | nil => rfl
  | cons x xs ih =>
    have ch (c : Bool) (v : Answer) : (charged c i v).result = v.result := by
      cases c <;> rfl
    simp only [meaning,ch]
    split
    · rfl
    · apply ih

inductive Trace where
  | fault
  | returned (v : Int)
  | debit (index : Nat) (rest : Trace)

def emit (v : Int) (ds : List Nat) : Trace := ds.foldr Trace.debit (.returned v)

def execute (p : Fold) (pair : Bool) (n k : Int) (i : Nat) (a : Int)
    (pay : Bool) : List UInt8 → Trace
  | [] => .debit i (match run (p.finish n k i a) with
    | none => .fault
    | some v => .returned v)
  | x :: xs =>
    let b : Int := x.toNat
    let t := match run (p.stop n k i a b) with
      | none => .fault
      | some v =>
        if v = 1 then
          match run (p.hit n k i a b) with
          | none => .fault
          | some out => .returned out
        else
          match run (p.next n k i a b) with
          | none => .fault
          | some a' => execute p pair n k (i+1) a' (!(pair && pay)) xs
    if pay then .debit i t else t

theorem byte_bound (x : UInt8) : (x.toNat : Int) ≤ 255 := by
  have h := x.toBitVec.isLt
  change x.toNat < 256 at h
  omega

theorem simulate {p s : Fold} {inv : Bound} {packed : Bool}
    (h : ScanVC p s inv packed) (pair : Bool) (n k : Int)
    (hk : 0 ≤ k) (hk' : k ≤ 255) (hn : n ≤ 4096)
    (i : Nat) (a : Int) (pay : Bool) (xs : List UInt8)
    (pos : (i : Int) + xs.length = n) (ha : Inv inv i a) :
    let r := meaning s pair n k i a pay xs
    execute p pair n k i a pay xs = emit r.result r.debits ∧ Output packed n r.result := by
  induction xs generalizing i a pay with
  | nil =>
    simp at pos
    subst n
    obtain ⟨ok,post⟩ := h.done i k a (by omega) hn hk hk' ha
    simp [meaning, execute, matched ok, emit, post]
  | cons x xs ih =>
    simp at pos
    obtain ⟨ok,yes,no⟩ := h.step n k i a x.toNat (by omega) (by omega) hn hk hk'
      (by omega) (byte_bound x) ha
    by_cases c : value (s.stop n k i a x.toNat) = 1
    · obtain ⟨out,post⟩ := yes c
      cases pay <;> simp [meaning, execute, matched ok, c, matched out, charged, emit, post]
    · obtain ⟨next,hnext⟩ := no c
      have recStep := ih (i+1) (value (s.next n k i a x.toNat)) (!(pair && pay))
        (by omega) (by simpa using hnext)
      cases pay <;> simpa [meaning, execute, matched ok, c, matched next, charged, emit] using recStep

inductive Status where
  | trap | exhausted | success (v : Int)

structure Run where
  status : Status
  remaining : Nat
  paid : List Nat

def meter : Trace → Nat → Run
  | .fault, b => ⟨.trap,b,[]⟩
  | .returned v,b => ⟨.success v,b,[]⟩
  | .debit _ _,0 => ⟨.exhausted,0,[]⟩
  | .debit i rest,b+1 =>
    let r := meter rest b
    { r with paid := i :: r.paid }

def expected (r : Answer) (b : Nat) : Run :=
  ⟨if r.debits.length ≤ b then .success r.result else .exhausted,
    b - r.debits.length, r.debits.take b⟩

theorem exact_fuel (v : Int) (ds : List Nat) (b : Nat) :
    meter (emit v ds) b = expected ⟨v,ds⟩ b := by
  induction ds generalizing b with
  | nil => simp [meter,emit,expected]
  | cons i ds ih =>
    cases b with
    | zero => simp [meter,emit,expected]
    | succ b =>
      change meter (.debit i (emit v ds)) (b+1) = _
      simp [meter,ih,expected]

def ScanCorrect (p s : Fold) (packed pair : Bool) : Prop :=
  ∀ (key : UInt8) (xs : List UInt8), xs.length ≤ 4096 → ∀ b : Nat,
    let n : Int := xs.length
    let r := meaning s pair n key.toNat 0 0 true xs
    meter (execute p pair n key.toNat 0 0 true xs) b = expected r b ∧
    Output packed n r.result

theorem scan_sound {p s : Fold} {inv : Bound} {packed : Bool}
    (h : ScanVC p s inv packed) (pair : Bool) : ScanCorrect p s packed pair := by
  intro key xs bound b
  have start : Inv inv (↑(0:Nat)) 0 := by cases inv <;> simp [Inv]
  have sim := simulate h pair xs.length key.toNat (by omega) (byte_bound key)
    (by omega) 0 0 true xs (by simp) start
  exact ⟨(congrArg (fun t => meter t b) sim.1).trans (exact_fuel _ _ b), sim.2⟩

end Contracts

namespace Contracts

/-- Read-only tool ABI premise. The key and the data share one initialized,
    stable memory at a base whose packed signed result is representable. -/
structure Slice (mem : Nat → Option UInt8) (p : Nat) (raw : List UInt8) : Prop where
  addr : p + 1 < 2147483648
  size : raw.length ≤ 4096
  live : ∀ i : Nat, i < raw.length → mem (p+i) = raw[i]?

def pack (p len : Nat) := p * 4294967296 + len

theorem pack_inverse (p len : Nat) (hp : p < 2147483648) (hl : len ≤ 4096) :
    Fits (pack p len) ∧ pack p len / 4294967296 = p ∧
      pack p len % 4294967296 = len := by
  unfold Fits pack
  omega

theorem load_valid {mem p raw} (h : Slice mem p raw)
    (i : Nat) (hi : i < raw.length) :
    p+i < 4294967296 ∧ mem (p+i) = some raw[i] := by
  have := h.addr
  have := h.size
  exact ⟨by omega, (h.live i hi).trans (List.getElem?_eq_getElem hi)⟩

/-- When the first byte is the key, a scan at i loads the original byte i+1.
    No alias can change the value while the read-only premise holds. -/
theorem keyed_loads {mem p k xs} (h : Slice mem p (k :: xs)) :
    mem p = some k ∧ ∀ i : Nat, ∀ hi : i < xs.length,
      p+1+i < 4294967296 ∧ mem (p+1+i) = some xs[i] := by
  constructor
  · exact (load_valid h 0 (by simp)).2
  · intro i hi
    have fact := load_valid h (i+1) (by simpa using hi)
    simpa [Nat.add_assoc,Nat.add_comm 1 i] using fact

def PackedCorrect (p s : Fold) (pair keyed : Bool) : Prop :=
  ∀ (key : UInt8) (xs : List UInt8) (ptr : Nat) (mem : Nat → Option UInt8),
    Slice mem ptr (if keyed then key :: xs else xs) →
    (keyed = false → key = 0) →
    let start := if keyed then ptr + 1 else ptr
    let r := meaning s pair xs.length key.toNat 0 0 true xs
    (keyed = true → mem ptr = some key) ∧
    (∀ i : Nat, ∀ hi : i < xs.length, start+i < 4294967296 ∧ mem (start+i) = some xs[i]) ∧
    (∀ b, meter (execute p pair xs.length key.toNat 0 0 true xs) b = expected r b) ∧
    0 ≤ r.result ∧ r.result.toNat ≤ xs.length ∧
    Fits (pack start r.result.toNat) ∧
    pack start r.result.toNat / 4294967296 = start ∧
    pack start r.result.toNat % 4294967296 = r.result.toNat

theorem packed_sound {p s : Fold} {pair : Bool} (h : ScanCorrect p s true pair)
    (keyed : Bool) : PackedCorrect p s pair keyed := by
  intro key xs ptr mem slice _
  have bound : xs.length ≤ 4096 := by
    have sz := slice.size
    cases keyed <;> simp at sz <;> omega
  have safeOutput := (h key xs bound 0).2.2 rfl
  obtain ⟨lo,hi⟩ := safeOutput
  have addr := slice.addr
  refine ⟨?_,?_,fun b => (h key xs bound b).1,lo,?_,pack_inverse _ _ ?_ ?_⟩
  · intro e
    subst keyed
    exact (keyed_loads slice).1
  · cases keyed
    · exact load_valid slice
    · exact (keyed_loads slice).2
  · omega
  · cases keyed <;> simp <;> omega
  · omega

end Contracts
