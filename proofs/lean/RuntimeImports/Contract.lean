import RuntimeImports.Journal

namespace RuntimeImports
open Listing (PC shape schedule applyTrace follows code)

structure Package where
  parent : SolverHost.Package
  abi : List Signature
  graphs : List HttpExchange.Listing.Graph
  limits : List Nat

def canonical : Package :=
  ⟨SolverHost.Witness.subject,ops.map signature,code,[ReadRuntime.page,ceiling]⟩

def linked (p : Package) :=
  SolverHost.linked p.parent && decide (p.abi = ops.map signature ∧ p.graphs = code ∧
    p.limits = [65536,1073741824])

theorem exact_package {p} : linked p = true ↔ p = canonical := by
  cases p
  simp [linked,canonical,SolverHost.exact_package,SolverHost.Witness.same,ReadRuntime.page,ceiling]

/-- Parameters and provider observations are independent inputs to the check.
    An incoming balance is the remaining cooperative fuel at callback entry. -/
structure Call where
  solver : Bool
  phase : Stage
  budget : Nat
  limit : Nat
  start : State
  request : Request
  wrongKind : Bool
  deriving DecidableEq, Repr

def Ready (c : Call) :=
  c.start.valid c.limit ∧ c.start.fuel ≤ c.budget ∧ c.budget < 2^64

instance (c) : Decidable (Ready c) := by unfold Ready State.valid Heap.fits; infer_instance

/-- A lower bound on diagnostic disclosure. The typed trap alone omits
    the guest-controlled signed integer printed by AllocSizeError. -/
def disclosed : Request → Option Int
  | .alloc n _ => if n.toInt < 0 then some n.toInt else none
  | _ => none

structure Record where
  call : Call
  abi : Signature
  path : List PC
  effect : Event
  result : Reply
  final : Listing.Store
  detail : Option Int
  deriving DecidableEq, Repr

def expected (c : Call) :=
  let e := step c.limit c.start c.request
  let path := schedule c.wrongKind (shape e)
  Record.mk c (signature c.request.op) path e (reply c.phase c.budget c.start e)
    (applyTrace c.start e path) (disclosed c.request)

def matchesCall (c : Call) (r : Record) :=
  decide (Ready c ∧ r = expected c) &&
    decide (select c.solver r.abi = some (.internal c.request.op))

def verify (p : Package) (c : Call) (r : Record) :=
  linked p && matchesCall c r

variable {p : Package} {c : Call} {r : Record}

theorem checked : verify p c r = true ↔ p = canonical ∧ Ready c ∧ r = expected c := by
  simp only [verify,Bool.and_eq_true,exact_package,matchesCall,decide_eq_true_eq,dispatch]
  constructor
  · exact fun ⟨a,b,_⟩ => ⟨a,b⟩
  · rintro ⟨a,b,rfl⟩;exact ⟨a,⟨b,rfl⟩,rfl⟩

theorem valid (h : Ready c) : verify canonical c (expected c) = true :=
  checked.mpr ⟨rfl,h,rfl⟩

theorem bound (ok : verify p c r = true) :
    r.call = c ∧ select c.solver r.abi = some (.internal c.request.op) ∧
    follows p.graphs r.path = true ∧ r.final.state = after c.limit c.start c.request ∧
    r.final.state.valid c.limit ∧ r.final.state.fuel + r.effect.cost = c.start.fuel ∧
    (r.final.exhausted = true ↔ r.effect = .exhausted) := by
  obtain ⟨rfl,h,rfl⟩ := checked.mp ok
  simp only [expected,Listing.complete,beq_iff_eq]
  exact ⟨trivial,dispatch.mpr rfl,Listing.compiled ..,rfl,preserved h.1 _,(progress ..).1,trivial⟩

theorem interrupted {cut} (ok : verify p c r = true) (pre : cut <+: r.path) (ne : cut ≠ r.path) :
    let state := (applyTrace c.start r.effect cut).state
    Listing.Change.finish ∉ cut.flatMap (Listing.changes (shape r.effect)) ∧
    state.valid c.limit ∧ r.final.state.fuel ≤ state.fuel ∧ state.fuel ≤ c.start.fuel ∧
    c.start.heap.bump ≤ state.heap.bump ∧ state.heap.bump ≤ r.final.state.heap.bump ∧
    c.start.heap.size ≤ state.heap.size ∧ state.heap.size ≤ r.final.state.heap.size := by
  have h := (bound ok).2.2.2.2.1
  obtain ⟨_,ready,rfl⟩ := checked.mp ok
  have a := ready.1
  simp only [expected,Listing.complete] at pre ne h ⊢
  obtain ⟨f,g,u,v,w,x⟩ := Listing.between (s:=c.start) (e:=step c.limit c.start c.request) pre
  refine ⟨(Listing.pending pre ne).2,?_,f,g,w,x,u,v⟩
  exact ⟨⟨Nat.lt_of_le_of_lt x h.1.1,Nat.le_trans v h.1.2.1,h.1.2.2⟩,Nat.lt_of_le_of_lt g a.2⟩

theorem diagnostic {n a} (ok : verify p c r = true) (req : c.request = .alloc n a)
    (bad : n.toInt < 0) :
    r.detail = some n.toInt ∧ r.effect = .allocation .negative 0 ∧ r.result = .trap := by
  obtain ⟨_,_,rfl⟩ := checked.mp ok
  simp only [expected,req,disclosed,step,plan,if_pos bad,Int.toNat_of_nonpos (Int.le_of_lt bad)]
  cases c.phase <;> exact ⟨trivial,trivial,rfl⟩

end RuntimeImports
