import HttpWatch.Witness

namespace HttpExchange
open HttpHost HttpWatch
open KeyValue (Bytes)

/-- The serializer describes one logical application request. Separate
    physical connections, proxy traffic and retries are outside this model. -/
abbrev Format := Nat → Request → Bytes

structure Flight where
  index : Nat
  intended : Request
  endpoint : Option Request := none
  sent : Bytes := []
  observed : Bytes := []
  deriving DecidableEq, Repr

/-- These observations stay private. A receipt concerns request bytes
    observed at the other end, never an inference from the status code. -/
inductive Action where
  | signal (e : Event)
  | bindTarget (index : Nat) (actual : Request)
  | transmit (index : Nat) (bytes : Bytes)
  | receipt (index : Nat) (bytes : Bytes)
  | settle (index : Nat) (reply : Reply)
  deriving DecidableEq, Repr

def erase : Action → Option Event
  | .signal e => some e
  | _ => none

structure Tape where
  closed : List (Flight × Reply) := []
  live : Option Flight := none
  deriving DecidableEq, Repr

def Tape.requests (s : Tape) :=
  s.closed.map (fun x => x.1.intended) ++ s.live.toList.map Flight.intended

def Tape.active (s : Tape) (i : Nat) : Option Flight := do
  let f ← s.live
  guard (i = f.index)
  return f

def lastAllowed (j : Job) (f : Flight) : Reply → Bool
  | .pending => j.abandoned
  | .failed => true
  | .response .. => f.endpoint.isSome

def Tape.step (s : Tape) (j : Job) (fmt : Format) : Action → Option Tape
  | .signal (.worker t _) =>
    if s.live.isSome then none else
      match request t with
      | some q => some { s with live := some ⟨s.closed.length,q,none,[],[]⟩ }
      | none => some s
  | .signal _ => some s
  | .bindTarget i actual => do
    let f ← s.active i
    guard (f.endpoint = none ∧ actual = f.intended ∧
      j.parser.parse actual.url.absolute = some actual.url)
    return {s with live := some {f with endpoint := some actual}}
  | .transmit i bs => do
    let f ← s.active i
    let sent := f.sent ++ bs
    guard (f.endpoint.isSome ∧ bs ≠ [] ∧ sent <+: fmt i f.intended)
    return {s with live := some {f with sent}}
  | .receipt i bs => do
    let f ← s.active i
    let observed := f.observed ++ bs
    guard (bs ≠ [] ∧ observed <+: f.sent)
    return {s with live := some {f with observed}}
  | .settle i y => do
    let f ← s.active i
    guard (lastAllowed j f y ∧ y = j.peer i f.intended)
    return ⟨s.closed ++ [(f,y)],none⟩

def scan (j : Job) (fmt : Format) : Tape → List Action → Option Tape
  | s,[] => some s
  | s,x::xs => (s.step j fmt x).bind fun t => scan j fmt t xs

theorem active_iff {s i f} : Tape.active s i = some f ↔ s.live = some f ∧ i = f.index := by
  simp [Tape.active,Option.bind_eq_bind,Option.bind_eq_some_iff,guard]

theorem join {j fmt s xs ys} :
    scan j fmt s (xs ++ ys) = (scan j fmt s xs).bind fun t => scan j fmt t ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp [scan,ih,Option.bind_assoc]

theorem split_scan {j fmt s t xs ys} (h : scan j fmt s (xs ++ ys) = some t) :
    ∃ u, scan j fmt s xs = some u ∧ scan j fmt u ys = some t := by
  rw [join] at h
  exact Option.bind_eq_some_iff.mp h

end HttpExchange
