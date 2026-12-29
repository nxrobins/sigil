import SolverHost.Prefix

namespace SolverHost
open Listing (Code Frames frames stop linear Paths)

structure Package where
  parent : DigestHost.Package
  image : FileWrite.Image
  code : Code
  limits : List Nat

def canonical : Package :=
  ⟨DigestHost.Witness.subject,template,Listing.code,[256,cap,limit]⟩

def linked (p : Package) :=
  DigestHost.linked p.parent && decide (p.image = template ∧ p.code = Listing.code ∧
    p.limits = [256,1048576,1000000])

theorem exact_package {p} : linked p = true ↔ p = canonical := by
  cases p
  simp [linked,canonical,DigestHost.exact_package,DigestHost.Witness.same,cap,limit]

structure Filter where
  compiled : Bool
  enabled : Bool
  deriving DecidableEq, Repr

def project (f : Filter) (xs : List Event) :=
  if f.compiled && f.enabled then
    xs.filter (fun | .deniedTrace .. => true | _ => false)
  else []

structure Evidence where
  blocks : Frames
  actions : List Event
  diagnostics : List Event
  remaining : Nat
  deriving DecidableEq, Repr

def expected (c : Call) (fuel : Nat) (f : Filter) (r : Route) : Evidence :=
  let xs := history c r
  ⟨frames (stop r),xs,project f xs,fuel - 1⟩

def Ready (c : Call) (fuel : Nat) := c.grants ≤ 256 ∧ 0 < fuel
instance (c fuel) : Decidable (Ready c fuel) := by unfold Ready; infer_instance

def matchesCall (c : Call) (fuel : Nat) (o : Observation) (f : Filter) (e : Evidence) :=
  decide (Ready c fuel ∧ e = expected c fuel f (route c o))

/-- A relative check against an explicit observation. Nothing here establishes
    that a solver returned that observation or authenticates the supplied call. -/
def verify (p : Package) (c : Call) (fuel : Nat) (o : Observation) (f : Filter)
    (e : Evidence) : Option Int :=
  if linked p && matchesCall c fuel o f e
  then some (route c o).code else none

variable {p : Package} {c : Call} {fuel : Nat} {o : Observation} {f : Filter}
  {e : Evidence} {z : Int}

theorem verified : verify p c fuel o f e = some z ↔
    p = canonical ∧ Ready c fuel ∧ e = expected c fuel f (route c o) ∧
    z = (route c o).code := by
  unfold verify matchesCall
  split <;> simp_all [exact_package] <;> grind

theorem mismatched (wrong : matchesCall c fuel o f e = false) :
    verify p c fuel o f e = none := by simp [verify,wrong]

theorem complete (h : Ready c fuel) (o f) :
    verify canonical c fuel o f (expected c fuel f (route c o)) = some (route c o).code :=
  verified.mpr ⟨rfl,h,rfl,rfl⟩

theorem checked (ok : verify p c fuel o f e = some z) :
    Paths p.code e.blocks ∧
    e.actions = (linear e.blocks).flatMap (Listing.atBlock c (route c o)) ∧
    e.diagnostics = project f e.actions ∧ e.actions = before c (route c o) ++ [.reply z] ∧
    e.remaining + 1 = fuel ∧
    ∀ pcs, pcs <+: linear e.blocks → pcs ≠ linear e.blocks →
      ∀ v, Event.reply v ∉ pcs.flatMap (Listing.atBlock c (route c o)) := by
  obtain ⟨rfl,⟨_,enough⟩,rfl,rfl⟩ := verified.mp ok
  exact ⟨Listing.compiled _,(Listing.projection c _).symm,rfl,rfl,Nat.sub_add_cancel enough,
    fun _ cut diff => Listing.pending cut diff⟩

end SolverHost
