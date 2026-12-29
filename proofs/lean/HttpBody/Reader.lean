import HttpExchange.Witness

namespace HttpBody
open HttpHost HttpWatch HttpExchange
open KeyValue (Bytes valueCap)

/-- Observations at the decoded Read interface, after Take clips the
    capacity. Calls internal to ureq and zero-capacity probes are hidden. -/
inductive Pull where
  | data (capacity : Nat) (bytes : Bytes)
  | interrupted (capacity : Nat)
  | fault (capacity : Nat)
  | zero (capacity : Nat)
  | exhausted
  | bufferError
  deriving DecidableEq, Repr

/-- A body task marks entry, before the first read. Caller actions may
    occur between any two reads, even after the receiver disconnects. -/
inductive Tick where
  | outer (x : Action)
  | pull (x : Pull)
  deriving DecidableEq, Repr

def project : Tick → Option Action
  | .outer x => some x
  | _ => none

inductive Op where
  | start (target : Read)
  | input (x : Pull)
  | post (a : Answer)
  | release
  deriving DecidableEq, Repr

def observe : Tick → Option Op
  | .outer (.signal (.worker (.body b) _)) => some (.start b)
  | .outer (.signal (.worker (.post (.done a)) _)) => some (.post a)
  | .outer (.signal (.worker .dropGuard _)) => some .release
  | .pull x => some (.input x)
  | _ => none

inductive Cursor where
  | idle
  | taking (target : Read) (seen : Bytes)
  | closed (b : Read)
  deriving DecidableEq, Repr

def Cursor.bytes : Cursor → Bytes
  | .idle => []
  | .taking _ xs => xs
  | .closed b => b.bytes

def Cursor.valid (cap : Nat) : Cursor → Prop
  | .idle => True
  | .taking b xs => xs <+: b.bytes ∧ b.bytes.length ≤ cap+1
  | .closed b => b.bytes.length ≤ cap+1

def room (cap : Nat) (xs : Bytes) (n : Nat) : Prop :=
  0 < n ∧ xs.length + n ≤ cap + 1

instance (cap xs n) : Decidable (room cap xs n) := by unfold room; infer_instance

def closeAt (b : Read) (xs : Bytes) (s : End) : Option Cursor :=
  if b = ⟨xs,s⟩ then some (.closed b) else none

def consume (cap : Nat) (b : Read) (xs : Bytes) : Pull → Option Cursor
  | .data n ys =>
    if room cap xs n ∧ ys ≠ [] ∧ ys.length ≤ n ∧ xs ++ ys <+: b.bytes
    then some (.taking b (xs ++ ys)) else none
  | .interrupted n => if room cap xs n then some (.taking b xs) else none
  | .fault n => if room cap xs n then closeAt b xs .failed else none
  | .zero n => if room cap xs n then closeAt b xs .eof else none
  | .exhausted => if xs.length = cap+1 then closeAt b xs .eof else none
  | .bufferError => closeAt b xs .failed

def outcome (cap : Nat) (b : Read) : Option Answer :=
  match b.stop with
  | .pending => none
  | .failed => some (.deny (-502))
  | .eof => some (if b.bytes.length > cap then .deny (-413) else .pass b.bytes)

theorem host_answer (b : Read) : outcome valueCap b = finish b := by
  cases b with | mk bs stop => cases stop <;> rfl

def move (cap : Nat) : Cursor → Op → Option Cursor
  | .idle, .start b =>
    if b.bytes.length ≤ cap+1 then some (.taking b []) else none
  | .idle, .post (.deny _) | .idle, .release => some .idle
  | .taking b xs, .input x => consume cap b xs x
  | .taking b xs, .release => closeAt b xs .pending
  | .closed b, .post a => if outcome cap b = some a then some (.closed b) else none
  | .closed b, .release => some (.closed b)
  | _, _ => none

def check (cap : Nat) : Cursor → List Op → Option Cursor
  | s, [] => some s
  | s, x::xs => (move cap s x).bind fun u => check cap u xs

def trace (xs : List Tick) := check valueCap .idle (xs.filterMap observe)

def appendBytes : Op → Bytes
  | .input (.data _ ys) => ys
  | _ => []

def received (xs : List Tick) := (xs.filterMap observe).flatMap appendBytes

end HttpBody
