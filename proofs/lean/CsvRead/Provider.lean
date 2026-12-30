import Std

/- One outer file read. The context fixes a fresh guest with the reviewed
   exports, its path at 1024, and the validated grant set. Canonical path
   components and the identity of an opened object are host observations.
   A successful lookup by itself does not justify an object identity. -/
namespace CsvRead

abbrev Bytes := List UInt8
abbrev Path := List Bytes
abbrev fileLimit := 5242880
abbrev pathLimit := 65536
abbrev memoryLimit := 16777216
abbrev word := 4294967296

structure Object where
  path : Path
  key : Nat
  deriving DecidableEq, Repr

/-- FsIO and NetIO are the categories compared for this certificate.
    Roots are the host's installed, resolved component lists. -/
structure Request where
  input : Bytes
  roots : List Path
  netIO : Bool := false
  deriving DecidableEq, Repr

def Request.bump (r : Request) := 1024 + r.input.length
def Request.text (r : Request) := String.fromUTF8? (ByteArray.mk r.input.toArray)
def Request.category (r : Request) : Bool := !r.roots.isEmpty && !r.netIO
def Request.allows (r : Request) (p : Path) : Bool := r.roots.any (·.isPrefixOf p)

theorem category_iff (r : Request) :
    r.category = true ↔ r.roots ≠ [] ∧ r.netIO = false := by
  simp [Request.category]

theorem allows_iff (r : Request) (p : Path) :
    r.allows p = true ↔ ∃ root ∈ r.roots, root <+: p := by
  simp [Request.allows]

/-- An unsuccessful whole-file read can have touched a payload. No
    correspondence with a file's advertised length is assumed. -/
inductive Transfer where
  | unopened
  | interrupted (object : Object) (seen : Bytes)
  | complete (object : Object) (delivered : Bytes)
  deriving DecidableEq, Repr

inductive Storage where
  | unavailable | afterBump | written
  deriving DecidableEq, Repr

structure World where
  lookup : String → Option Object
  fetch : Path → Transfer
  store : Storage

def Transfer.opened : Transfer → Option Object
  | .unopened => none
  | .interrupted o _ | .complete o _ => some o

/-- A premise about the installation, not a property of canonical strings.
    It is needed even on a read that failed after opening a file. -/
def Stable (w : World) (r : Request) : Prop :=
  ∀ s obj actual, r.text = some s → w.lookup s = some obj → r.allows obj.path = true →
    (w.fetch obj.path).opened = some actual → actual = obj

inductive Issue where
  | longPath | malformed | unresolved | forbidden | io | tooLarge | reserve | copy
  deriving DecidableEq, Repr

def Issue.code : Issue → Nat
  | .malformed => 400
  | .forbidden => 403
  | .unresolved | .io => 404
  | .longPath | .tooLarge => 413
  | .reserve | .copy => 500

inductive Event where
  | call (path : Bytes)
  | canonicalize (name : String)
  | resolved (result : Option Object)
  | check (path : Path) (allowed : Bool)
  | read (path : Path)
  | received (transfer : Transfer)
  | bump (from_ to_ : Nat)
  | write (base : Nat) (data : Bytes)
  | reply (value : Int)
  deriving DecidableEq, Repr

inductive Response where
  | error (reason : Issue)
  | data (base : Nat) (xs : Bytes)
  deriving DecidableEq, Repr

def Response.raw : Response → Int
  | .error e => -(e.code : Int)
  | .data p xs => ↑(p * word + xs.length)

structure History where
  events : List Event
  result : Response
  deriving DecidableEq, Repr

def finish (es : List Event) (ans : Response) : History :=
  ⟨es ++ [.reply ans.raw], ans⟩

def place (p : Nat) (storage : Storage) (xs : Bytes) (es : List Event) : History :=
  if xs.length > fileLimit then finish es (.error .tooLarge)
  else if p + xs.length > memoryLimit ∨ storage = .unavailable then finish es (.error .reserve)
  else
    let advanced := es ++ [.bump p (p + xs.length)]
    if storage = .afterBump then finish advanced (.error .copy)
    else finish (advanced ++ [.write p xs]) (.data p xs)

def fetch (r : Request) (w : World) (p : Path) (es : List Event) : History :=
  let t := w.fetch p
  let trace := es ++ [.read p, .received t]
  match t with
  | .unopened | .interrupted .. => finish trace (.error .io)
  | .complete _ xs => place r.bump w.store xs trace

def prelude (r : Request) (s : String) (obj : Object) (ok : Bool) : List Event :=
  [.call r.input, .canonicalize s, .resolved (some obj), .check obj.path ok]

def authorize (r : Request) (w : World) (s : String) : History :=
  match w.lookup s with
  | none => finish [.call r.input, .canonicalize s, .resolved none] (.error .unresolved)
  | some o =>
    if r.allows o.path then fetch r w o.path (prelude r s o true)
    else finish (prelude r s o false) (.error .forbidden)

def provider (r : Request) (w : World) : History :=
  if r.input.length > pathLimit then finish [.call r.input] (.error .longPath)
  else match r.text with
    | none => finish [.call r.input] (.error .malformed)
    | some s => authorize r w s

/-- Category mismatch is a pre-execution refusal. This is only the FsIO and
    NetIO test after the original, fresh certificate checks. -/
def mediate (r : Request) (w : World) : Option History :=
  if r.category then some (provider r w) else none

theorem rejected (r w) : mediate r w = none ↔ r.roots = [] ∨ r.netIO = true := by
  simp [mediate, Request.category]
  by_cases h : r.roots = [] <;> simp [h]

theorem pack_error (e : Issue) :
    (Response.error e).raw = -(e.code : Int) ∧ -501 < (Response.error e).raw ∧
    (Response.error e).raw < 0 := by
  cases e <;> decide

end CsvRead
