import FileWrite.Decode

namespace KeyValue

abbrev Bytes := FileWrite.Bytes
abbrev Slice := FileWrite.Slice
abbrev Fault := FileWrite.Fault
abbrev namespaceCap := 256
abbrev keyCap := 1024
abbrev valueCap := FileWrite.bodyCap
abbrev page := 65536
abbrev word := 4294967296

inductive Method (α : Type) where
  | get | put (value : α) | delete
  deriving DecidableEq, Repr

abbrev Op := Method Bytes

structure Input where
  memory : Bytes
  bump : Nat
  exports : Bool := true
  deriving DecidableEq, Repr

structure Call where
  input : Input
  ns : Slice
  key : Slice
  method : Method Slice
  deriving DecidableEq, Repr

structure Intent where
  label : String
  key : Bytes
  op : Op
  deriving DecidableEq, Repr

def payload (c : Call) : Except Fault Op :=
  match c.method with
  | .get => .ok .get
  | .delete => .ok .delete
  | .put v =>
    match FileWrite.copy c.input.memory valueCap v with
    | .error f => .error f
    | .ok bs => .ok (.put bs)

def decode (c : Call) : Except Fault Intent :=
  if c.input.exports then
    match FileWrite.copy c.input.memory namespaceCap c.ns with
    | .error f => .error f
    | .ok raw =>
      match String.fromUTF8? (ByteArray.mk raw.toArray) with
      | none => .error .utf8
      | some label =>
        match FileWrite.copy c.input.memory keyCap c.key with
        | .error f => .error f
        | .ok key =>
          match payload c with
          | .error f => .error f
          | .ok op => .ok ⟨label,key,op⟩
  else .error .exports

/-- Root numbers denote resolved physical stores. Aliasing labels can
    reach the same store. Names are the provider's opaque key identifiers. -/
structure Slot where
  root : Nat
  name : Bytes
  deriving DecidableEq, Repr

abbrev Grants := List (String × Nat)

structure Policy where
  reads : Grants
  writes : Grants
  naming : Bytes → Bytes

def first (label : String) : Grants → Option Nat
  | [] => none
  | (name,root) :: gs => if name = label then some root else first label gs

def Policy.roots (p : Policy) : Op → Grants
  | .get => p.reads
  | .put _ | .delete => p.writes

def Policy.locate (p : Policy) (i : Intent) (root : Nat) : Slot :=
  ⟨root,p.naming i.key⟩

inductive Decision where
  | early (f : Fault)
  | denied (i : Intent)
  | selected (i : Intent) (slot : Slot)
  deriving DecidableEq, Repr

def gate (p : Policy) (c : Call) : Decision :=
  match decode c with
  | .error f => .early f
  | .ok i =>
    match first i.label (p.roots i.op) with
    | none => .denied i
    | some root => .selected i (p.locate i root)

/-- No earlier grant for the same label may be skipped. -/
def Permitted (p : Policy) (c : Call) (i : Intent) (s : Slot) : Prop :=
  decode c = .ok i ∧ s.name = p.naming i.key ∧
    ∃ pre post, p.roots i.op = pre ++ (i.label,s.root) :: post ∧
      ∀ g ∈ pre, g.1 ≠ i.label

theorem ordered (label gs root) :
    first label gs = some root ↔
    ∃ pre post, gs = pre ++ (label,root) :: post ∧ ∀ g ∈ pre, g.1 ≠ label := by
  induction gs with
  | nil => simp [first]
  | cons g gs ih =>
    obtain ⟨name,r⟩ := g
    constructor
    · rw [first]
      split
      · rintro h
        subst name
        cases h
        exact ⟨[],gs,rfl,by simp⟩
      · rename_i ne
        intro h
        obtain ⟨pre,post,eq,before⟩ := ih.mp h
        exact ⟨(name,r)::pre,post,by rw [eq]; rfl,by
          intro x mem
          rcases List.mem_cons.mp mem with rfl | rest
          · exact ne
          · exact before _ rest⟩
    · rintro ⟨pre,post,eq,before⟩
      cases pre with
      | nil => cases eq; simp [first]
      | cons g pre =>
        obtain ⟨rfl,rest⟩ := List.cons.inj eq
        have ne := before (name,r) (by simp)
        rw [first,if_neg ne]
        exact ih.mpr ⟨pre,post,rest,fun x hx => before x (by simp [hx])⟩

theorem selected_iff {p c i s} : gate p c = .selected i s ↔ Permitted p c i s := by
  constructor
  · unfold gate
    intro h
    split at h
    · contradiction
    · rename_i j hj
      split at h
      · contradiction
      · rename_i root hr
        cases h
        exact ⟨hj,rfl,(ordered ..).mp hr⟩
  · rintro ⟨d,name,grants⟩
    simp only [gate,d,(ordered ..).mpr grants]
    cases s
    simp_all [Policy.locate]

end KeyValue
