import DigestHost.Image

namespace DigestHost
open KeyValue (Input Resource Stage Space output Enough pack)
open FileWrite (Slice Fault copy bodyCap)

/-- Traverse large snapshots with the tail-recursive Boolean comparison.
    The equivalence proof keeps evidence checks exact. -/
local instance : DecidableEq Bytes := fun xs ys => decidable_of_iff (xs == ys) beq_iff_eq

structure Call where
  k : Kind
  input : Input
  arg : Slice
  deriving DecidableEq, Repr

inductive Path where
  | exports
  | invalid (fault : Fault)
  | accepted (xs : Bytes)
  deriving DecidableEq, Repr

def plan (c : Call) : Path :=
  if !c.input.exports then .exports else
  match copy c.input.memory bodyCap c.arg with
  | .error f => .invalid f
  | .ok xs => .accepted xs

abbrev View := DirectoryHost.View

def result (c : Call) (r : Resource) : Path → View
  | .exports => ⟨c.input,-500⟩
  | .invalid f => ⟨c.input,f.code⟩
  | .accepted xs =>
    let v := output c.input r (digest c.k xs)
    ⟨v.after,v.value⟩

/-- A trace method receives the packed pointer and length on success.
    Neither this type nor the trace projection contains raw input or digest. -/
inductive Trace where
  | entryNotRequired (method : String)
  | exit (method : String) (packed : Int) (size : Nat)
  deriving DecidableEq, Repr

structure Filter where
  compiled : Bool
  entry : Bool
  exit : Bool
  deriving DecidableEq, Repr

def Filter.emit (f : Filter) (t : Trace) : Bool := f.compiled && match t with
  | .entryNotRequired .. => f.entry
  | .exit .. => f.exit

inductive Event where
  | request (k : Kind) (arg : Slice)
  | trace (t : Trace)
  | exports (ok : Bool)
  | snapshot (xs : Bytes)
  | compute (k : Kind) (out : Bytes)
  | store (stage : Stage)
  | reply (v : Int)
  deriving DecidableEq, Repr

def done (c : Call) : Trace :=
  .exit c.k.name (pack c.input.bump c.k.size) c.k.size

def transfer (c : Call) (r : Resource) (xs : Bytes) :=
  (output c.input r (digest c.k xs)).stage

def effects (c : Call) (r : Resource) : Path → List Event
  | .exports | .invalid _ => []
  | .accepted xs =>
    [.snapshot xs,.compute c.k (digest c.k xs),.store (transfer c r xs)] ++
      if transfer c r xs = .delivered then [.trace (done c)] else []

def pre (c : Call) (r : Resource) (p : Path) :=
  [Event.request c.k c.arg,.trace (.entryNotRequired c.k.name),.exports c.input.exports] ++
    effects c r p

def history (c r p) := pre c r p ++ [.reply (result c r p).value]

def project (f : Filter) (xs : List Event) :=
  xs.filterMap fun
    | .trace t => if f.emit t then some t else none
    | _ => none

def Success (c : Call) (r : Resource) (xs : Bytes) :=
  c.input.exports = true ∧ copy c.input.memory bodyCap c.arg = .ok xs ∧
    Enough c.input r (digest c.k xs)

theorem capacity (k : Kind) (xs) : (digest k xs).length ≤ bodyCap := by
  rw [digest_size]; cases k <;> decide

theorem accepted {c xs} : plan c = .accepted xs ↔
    c.input.exports = true ∧ copy c.input.memory bodyCap c.arg = .ok xs := by
  unfold plan
  cases c.input.exports <;> cases copy c.input.memory bodyCap c.arg <;> simp

theorem delivered_iff {c r xs} : plan c = .accepted xs ∧ transfer c r xs = .delivered ↔
    Success c r xs := by
  rw [accepted,transfer,KeyValue.output_ok]
  simp [Success,and_assoc]

theorem valid_input {c xs} (ok : plan c = .accepted xs) :
    0 ≤ c.arg.ptr.toInt ∧ 0 ≤ c.arg.len.toInt ∧ xs.length = c.arg.len.toInt.toNat ∧
      xs.length ≤ 5242880 ∧ c.arg.ptr.toInt.toNat + xs.length ≤ c.input.memory.length ∧
      xs = (c.input.memory.drop c.arg.ptr.toInt.toNat).take c.arg.len.toInt.toNat :=
  FileWrite.exact_copy (accepted.mp ok).2

theorem invalid {c f} (ok : plan c = .invalid f) :
    f.code = -400 ∨ f.code = -413 := by
  unfold plan at ok
  (repeat' split at ok) <;> cases ok
  apply HttpShim.bounds; assumption

theorem fixed_size (i : Input) r k xs :
    Enough i r (digest k xs) ↔ Space i r (i.bump + k.size) ∧
      r.canBump = true ∧ r.canCopy = true := by
  have small := capacity k xs
  rw [digest_size] at small
  simp [Enough,KeyValue.valueCap,digest_size,small]

end DigestHost
