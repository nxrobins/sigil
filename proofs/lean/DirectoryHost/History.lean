import DirectoryHost.Image

namespace DirectoryHost
open ReadProvider (Tree Edit Trail normal absolute parse first clean follow apart applyEdits)
open KeyValue (Input Resource)

structure Call where
  input : Input
  arg : FileWrite.Slice

/-- A snapshot at resolution, then a log of edits through open. This
    does not assume that enumeration of a live directory is atomic. -/
structure World where
  resolve : String → Option Bytes
  roots : List Path
  root : Nat
  tree : Tree
  edits : List Edit

structure Permit where
  request : String
  path : Path
  base : Path
  trail : Trail
  deriving DecidableEq, Repr

structure Handle where
  key : Nat
  generation : Nat
  deriving DecidableEq, Repr

structure Batch where
  handle : Handle
  names : List Bytes
  eof : Bool
  deriving DecidableEq, Repr

inductive Attempt where
  | failed
  | opened (batch : Batch)
  deriving DecidableEq, Repr

inductive Route where
  | exports
  | text (code : Int)
  | missing (request : String)
  | denied (request : String) (path : Path)
  | allowed (permit : Permit) (attempt : Attempt)
  deriving DecidableEq, Repr

def decode (c : Call) := HttpHost.readText c.input.memory FileWrite.pathCap c.arg

def select (w : World) (c : Call) (a : Attempt) : Option Route := do
  if !c.input.exports then return .exports
  match decode c with
  | .deny e => return .text e
  | .pass s =>
    let some wire := w.resolve s | return .missing s
    let p ← parse wire
    let some base := first p w.roots | return .denied s p
    let t ← follow w.tree w.root p
    return .allowed ⟨s,p,base,t⟩ a

def consistent (w : World) : Route → Bool
  | .allowed q (.opened b) =>
    apart q.trail w.edits &&
    (follow (applyEdits w.tree w.edits) w.root q.path).any (·.key == b.handle.key) &&
    b.names.all clean
  | _ => true

def run (w : World) (c : Call) (a : Attempt) : Option Route :=
  (select w c a).filter (consistent w)

def Authorized (w : World) (c : Call) (q : Permit) :=
  c.input.exports = true ∧ decode c = .pass q.request ∧
  w.resolve q.request = some (absolute q.path) ∧ normal q.path = true ∧
  first q.path w.roots = some q.base ∧ follow w.tree w.root q.path = some q.trail

def Valid (w : World) (q : Permit) (b : Batch) :=
  apart q.trail w.edits = true ∧ q.trail.key = b.handle.key ∧ b.names.all clean = true

variable {w : World} {c : Call} {a a' : Attempt} {q : Permit} {b : Batch}

theorem selected : select w c a = some (.allowed q a') ↔
    Authorized w c q ∧ a = a' := by
  constructor
  · intro h
    unfold select at h
    (repeat' split at h) <;> simp only [Option.pure_def,Option.bind_eq_bind,
      Option.bind_eq_some_iff,Option.some.injEq,reduceCtorEq] at h <;> try contradiction
    obtain ⟨p,hp,h⟩ := h
    obtain ⟨norm,rfl⟩ := ReadProvider.decoded.mp hp
    split at h
    · simp only [Option.bind_eq_some_iff,Option.some.injEq,Route.allowed.injEq] at h
      obtain ⟨t,hit,rfl,rfl⟩ := h
      simp_all [Authorized]
    · cases h
  · obtain ⟨s,p,r,t⟩ := q
    rintro ⟨⟨ex,txt,res,norm,grant,hit⟩,rfl⟩
    simp [select,ex,txt,res,ReadProvider.render norm,grant,hit]

theorem valid (ok : Authorized w c q) :
    consistent w (.allowed q (.opened b)) = true ↔ Valid w q b := by
  cases safe : apart q.trail w.edits with
  | false => simp [consistent,Valid,safe]
  | true =>
    have same := ReadProvider.protected_prefix ok.2.2.2.2.2 safe (List.prefix_refl _)
    simp [consistent,Valid,safe,same]

theorem opened : run w c a = some (.allowed q (.opened b)) ↔
    Authorized w c q ∧ a = .opened b ∧ Valid w q b := by
  rw [run,Option.filter_eq_some_iff,selected]
  exact ⟨fun ⟨⟨ok,e⟩,h⟩ => ⟨ok,e,(valid ok).mp h⟩,
    fun ⟨ok,e,h⟩ => ⟨⟨ok,e⟩,(valid ok).mpr h⟩⟩

theorem unopened : run w c a = some (.allowed q .failed) ↔
    Authorized w c q ∧ a = .failed := by
  simp [run,Option.filter_eq_some_iff,selected,consistent]

end DirectoryHost
