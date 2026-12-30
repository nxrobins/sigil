import DigestHost.Prefix

namespace DigestHost
open KeyValue (Input Resource)
open Listing (Code Frames frames stop linear Paths)

structure Package where
  parent : DirectoryHost.Package
  suite : Suite
  code : Code
  limits : List Nat

def canonical : Package :=
  ⟨DirectoryHost.Witness.subject,standard,Listing.code,[FileWrite.bodyCap,FileWrite.bodyCap]⟩

def linked (p : Package) :=
  DirectoryHost.linked p.parent && decide (p.suite = standard ∧ p.code = Listing.code ∧
    p.limits = [5242880,5242880])

theorem exact_package {p} : linked p = true ↔ p = canonical := by
  cases p
  simp [linked,canonical,DirectoryHost.exact_package,DirectoryHost.Witness.same,FileWrite.bodyCap]

structure Evidence where
  blocks : Frames
  actions : List Event
  diagnostics : List Trace
  deriving DecidableEq, Repr

def expected (c : Call) (r : Resource) (f : Filter) (path : Path) : Evidence :=
  let xs := history c r path
  ⟨frames (stop c r path),xs,project f xs⟩

def verify (p : Package) (c : Call) (r : Resource) (f : Filter) (e : Evidence) : Option View :=
  if linked p && decide (c.input.bump < 2147483648 ∧ e = expected c r f (plan c)) then
    some (result c r (plan c))
  else none

/-- One fixed entry after startup. An image for the other method is not
    accepted for this invocation even though the signatures coincide. -/
def invoke (img : FileWrite.Image) (k : Kind) (i : Input) (ptr n : Int32)
    (r : Resource) : Option View := do
  guard (img = template k ∧ i.bump < 2147483648)
  let (arg,g) ← arguments ptr n
  let c := Call.mk k i arg
  let v := result c r (plan c)
  let reply ← FileWrite.returned g v.value
  return {v with value := reply}

variable {p : Package} {c : Call} {r : Resource} {f : Filter} {e : Evidence} {v : View}

theorem verified : verify p c r f e = some v ↔
    p = canonical ∧ e = expected c r f (plan c) ∧
      v = result c r (plan c) ∧ c.input.bump < 2147483648 := by
  unfold verify
  split <;> simp_all [exact_package] <;> grind

theorem complete (c : Call) (r f) (abi : c.input.bump < 2147483648) :
    verify canonical c r f (expected c r f (plan c)) = some (result c r (plan c)) :=
  verified.mpr ⟨rfl,rfl,rfl,abi⟩

theorem guest (ok : verify p c r f e = some v) :
    invoke (p.suite.image c.k) c.k c.input c.arg.ptr c.arg.len r = some v := by
  obtain ⟨rfl,_,rfl,abi⟩ := verified.mp ok
  obtain ⟨g,eq,ret⟩ := stack c.arg.ptr c.arg.len
  simp [invoke,canonical,fixed,guard,abi,eq,ret]

theorem wrong_method {k l : Kind} (ne : k ≠ l) (i ptr n r) :
    invoke (template k) l i ptr n r = none := by
  simp [invoke,guard,failure,mt distinct ne]

theorem sound (ok : verify p c r f e = some v) :
    Paths p.code e.blocks ∧
    e.actions = (linear e.blocks).flatMap (Listing.atBlock c r (plan c)) ∧
    e.diagnostics = project f e.actions ∧ e.actions = pre c r (plan c) ++ [.reply v.value] ∧
    ∀ pcs, pcs <+: linear e.blocks → pcs ≠ linear e.blocks →
      ∀ reply, Event.reply reply ∉ pcs.flatMap (Listing.atBlock c r (plan c)) := by
  obtain ⟨rfl,rfl,rfl,_⟩ := verified.mp ok
  exact ⟨Listing.compiled _,(Listing.projection c r (plan c)).symm,rfl,rfl,
    fun _ cut diff => Listing.pending cut diff⟩

theorem computed (ok : verify p c r f e = some v) {k bs} :
    Event.compute k bs ∈ e.actions ↔
    k = c.k ∧ ∃ xs, c.input.exports = true ∧
      FileWrite.copy c.input.memory FileWrite.bodyCap c.arg = .ok xs ∧ Standard.Answer k xs bs := by
  obtain ⟨_,rfl,_⟩ := verified.mp ok
  simp only [← and_assoc,← accepted,Standard.answer]
  cases plan c with
  | exports | invalid => simp [expected,history,pre,effects]
  | accepted xs =>
    simp [expected,history,pre,effects]
    grind

end DigestHost
