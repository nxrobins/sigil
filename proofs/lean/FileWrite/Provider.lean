import Std

/- The boundary is one call of the Unix ephemeral ffi.fs_write shim.
   Path components are canonical bytes supplied by a resolver. The object
   key for a new name denotes the authorized creation at that name. -/
namespace FileWrite

abbrev Bytes := List UInt8
abbrev Path := List Bytes
abbrev pathCap := 65536
abbrev bodyCap := 5242880

structure Object where
  path : Path
  key : Nat
  deriving DecidableEq, Repr

structure Slice where
  ptr : Int32
  len : Int32
  deriving DecidableEq, Repr

structure Guest where
  memory : Option Bytes
  bumpExport : Bool
  path : Slice
  body : Slice
  deriving DecidableEq, Repr

inductive Fault where
  | exports | bounds | tooLarge | utf8 | unresolved | noName | denied
  | noFollow | openIO | zero | writeIO
  deriving DecidableEq, Repr

def Fault.code : Fault → Int
  | .bounds | .utf8 | .noName => -400
  | .denied | .noFollow => -403
  | .unresolved => -404
  | .tooLarge => -413
  | .exports | .openIO | .zero | .writeIO => -500

def window (size cap : Nat) (p : Slice) : Except Fault (Nat × Nat) :=
  if p.len.toInt < 0 ∨ p.ptr.toInt < 0 then .error .bounds
  else if p.len.toInt.toNat > cap then .error .tooLarge
  else if p.ptr.toInt.toNat + p.len.toInt.toNat > size then .error .bounds
  else .ok (p.ptr.toInt.toNat, p.len.toInt.toNat)

def copy (m : Bytes) (cap : Nat) (p : Slice) : Except Fault Bytes :=
  match window m.length cap p with
  | .error f => .error f
  | .ok (a,n) => .ok ((m.drop a).take n)

def decode (g : Guest) : Except Fault (String × Bytes) :=
  match g.memory, g.bumpExport with
  | some m, true =>
    match copy m pathCap g.path with
    | .error f => .error f
    | .ok raw =>
      match String.fromUTF8? (ByteArray.mk raw.toArray) with
      | none => .error .utf8
      | some name =>
        match copy m bodyCap g.body with
        | .error f => .error f
        | .ok body => .ok (name,body)
  | _, _ => .error .exports

inductive Lookup where
  | unresolved | noName | found (target : Object)
  deriving DecidableEq, Repr

inductive Opened where
  | noFollow | failed | createdOrTruncated (actual : Object)
  deriving DecidableEq, Repr

structure Request where
  guest : Guest
  readRoots : List Path
  writeRoots : List Path

structure World where
  parentAndLeaf : String → Lookup
  openUnix : Path → Opened

def Request.allows (r : Request) (p : Path) : Bool := r.writeRoots.any (·.isPrefixOf p)

theorem allows_iff (r : Request) (p : Path) :
    r.allows p = true ↔ ∃ root ∈ r.writeRoots, root <+: p := by
  simp [Request.allows]

theorem read_only (r : Request) (h : r.writeRoots = []) (p) : r.allows p = false := by
  simp [Request.allows, h]

def Authorized (r : Request) (w : World) (o : Object) (xs : Bytes) : Prop :=
  ∃ s, decode r.guest = .ok (s,xs) ∧ w.parentAndLeaf s = .found o ∧
    ∃ root ∈ r.writeRoots, root <+: o.path

/-- The lookup designates a stable authorized object (or creation).
    This premise has to hold across the actual OS open. -/
def Stable (r : Request) (w : World) : Prop :=
  ∀ o xs actual, Authorized r w o xs →
    w.openUnix o.path = .createdOrTruncated actual → actual = o

end FileWrite
