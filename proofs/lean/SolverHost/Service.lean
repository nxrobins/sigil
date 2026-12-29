import SolverHost.Unique

namespace SolverHost
open FileWrite (copy)
open HttpHost (utf)

def cap : Nat := 1048576
def limit : Nat := 1000000

structure Call where
  grants : Nat
  input : KeyValue.Input
  arg : FileWrite.Slice
  deriving Repr

/-- An observation of the fresh backend. Empty means zero assertions,
    with no solver check. All other constructors require assertions. -/
inductive Observation where
  | empty | unknown | unsat | sat
  deriving DecidableEq, Repr

def Observation.code : Observation → Int
  | .empty => -400
  | .unknown => -408
  | .unsat => 0
  | .sat => 1

local instance : DecidableEq Bytes := fun x y => decidable_of_iff (x == y) beq_iff_eq

inductive Route where
  | denied | negative | over | exports | bounds
  | badText (xs : Bytes)
  | nul (xs : Bytes)
  | solve (xs : Bytes) (o : Observation)
  deriving DecidableEq, Repr

def Route.code : Route → Int
  | .denied => -403
  | .over => -413
  | .exports => -500
  | .negative | .bounds | .badText _ | .nul _ => -400
  | .solve _ o => o.code

/-- Call starts inside the linked callback after runtime validation.
    The full entry path checks the grant cap and pays fuel separately. -/
def route (c : Call) (o : Observation) : Route :=
  if c.grants = 0 then .denied else
  if c.arg.len.toInt < 0 then .negative else
  if c.arg.len.toInt.toNat > cap then .over else
  if !c.input.exports then .exports else
  match copy c.input.memory cap c.arg with
  | .error _ => .bounds
  | .ok xs =>
    if (utf xs).isNone then .badText xs
    else if xs.contains 0 then .nul xs
    else .solve xs o

def Valid (c : Call) (xs : Bytes) :=
  c.grants ≠ 0 ∧ c.input.exports = true ∧ copy c.input.memory cap c.arg = .ok xs ∧
    (utf xs).isNone = false ∧ xs.contains 0 = false

theorem solves {c o xs v} : route c o = .solve xs v ↔ Valid c xs ∧ v = o := by
  constructor
  · unfold route
    (repeat' split) <;> intro ok <;> cases ok
    simp_all [Valid,Option.isSome_iff_ne_none]
  · rintro ⟨⟨a,b,h,u,n⟩,rfl⟩
    obtain ⟨_,ll,len,size,_⟩ := FileWrite.exact_copy h
    have le : c.arg.len.toInt.toNat ≤ cap := len ▸ size
    unfold route
    rw [if_neg a,if_neg (Int.not_lt.mpr ll),if_neg (Nat.not_lt.mpr le),b,h]
    simp only [u,n,Bool.not_true,Bool.false_eq_true,if_false]

theorem bounds_code {c o} (h : route c o = .bounds) :
    ∃ f, copy c.input.memory cap c.arg = .error f ∧ f.code = -400 := by
  unfold route at h
  (repeat' split at h) <;> cases h
  refine ⟨_,by assumption,?_⟩
  rename_i hc
  unfold copy FileWrite.window at hc
  split at hc <;> cases hc
  rename_i eq
  (repeat' split at eq) <;> cases eq <;> first | rfl | contradiction

theorem permission {c o} : route c o = .denied ↔ c.grants = 0 := by
  unfold route
  (repeat' split) <;> simp_all

theorem snapshot {c xs} (h : Valid c xs) :
    0 ≤ c.arg.ptr.toInt ∧ 0 ≤ c.arg.len.toInt ∧ xs.length = c.arg.len.toInt.toNat ∧
    xs.length ≤ cap ∧ c.arg.ptr.toInt.toNat + xs.length ≤ c.input.memory.length ∧
    xs = (c.input.memory.drop c.arg.ptr.toInt.toNat).take c.arg.len.toInt.toNat :=
  FileWrite.exact_copy h.2.2.1

inductive Object where
  | config | context | solver | params
  deriving DecidableEq, Repr

inductive Event where
  | request (slice : FileWrite.Slice)
  | authority (allowed : Bool)
  | deniedTrace (name : String) (code : Int) (size : Nat)
  | length (n : Int32)
  | exports (ok : Bool)
  | attemptRead (slice : FileWrite.Slice)
  | snapshot (xs : Bytes)
  | decode (ok : Bool)
  | interiorNul (yes : Bool)
  | new (resource : Object)
  | setLimit (n : Nat)
  | install
  | parse (xs : Bytes)
  | assertions (present : Bool)
  | check (o : Observation)
  | release (resource : Object)
  | reply (code : Int)
  deriving DecidableEq, Repr

def deny := Event.deniedTrace "z3_check" (-403) 0

def backend (xs : Bytes) (o : Observation) : List Event :=
  [.new .config,.new .context,.new .solver,.new .params,.setLimit limit,.install,.parse xs,
   .assertions (o != .empty)] ++ (if o = .empty then [] else [.check o]) ++
  [.release .params,.release .solver,.release .context,.release .config]

def localEvents (c : Call) : Route → List Event
  | .denied => [.authority false,deny]
  | .negative | .over => [.authority true,.length c.arg.len]
  | .exports => [.authority true,.length c.arg.len,.exports false]
  | r =>
    [.authority true,.length c.arg.len,.exports true,.attemptRead c.arg] ++
    match r with
    | .badText xs => [.snapshot xs,.decode false]
    | .nul xs => [.snapshot xs,.decode true,.interiorNul true]
    | .solve xs o => [.snapshot xs,.decode true,.interiorNul false] ++ backend xs o
    | _ => []

def before (c : Call) (r : Route) := Event.request c.arg :: localEvents c r
def history (c : Call) (r : Route) := before c r ++ [.reply r.code]

end SolverHost
