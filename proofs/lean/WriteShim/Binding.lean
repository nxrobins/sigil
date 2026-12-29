import WriteShim.Trace

namespace WriteShim
open FileWrite
open WriteIdentity (Job Observation System)
open ReadHelpers (Program Done)

/-- All three identities are required. This is an offline comparison.
    A matching record cannot install roots, profiles or a trace policy. -/
structure Package where
  parent : HostOperations.Package
  blocks : Program Op
  uses : Bytes

def canonical : Package := ⟨HostOperations.Witness.subject,graph,table⟩

def bound (b : Package) :=
  HostOperations.bound b.parent && decide (b.blocks = graph) && decide (b.uses = table)

theorem exact_package {b} : bound b = true ↔ b = canonical := by
  simp only [bound,Bool.and_eq_true,HostOperations.linked,HostOperations.Witness.exact_package,
    decide_eq_true_eq]
  cases b
  simp [canonical,and_assoc]

def adapt : Opened → Attempt
  | .noFollow => .loop
  | .failed => .other
  | .createdOrTruncated o => .opened o

def prepare (j : Job) (z : WriteIdentity.Route) (xs : Bytes) (ts : List Turn) : Call :=
  let w := z.world j
  ⟨j.request xs,w.parentAndLeaf,fun p => adapt (w.openUnix p),ts⟩

theorem prepared (j z xs ts) : (prepare j z xs ts).world = z.world j := by
  have eq : ∀ a, (adapt a).view = a := by intro a; cases a <;> rfl
  simp [Call.world,prepare,eq]

structure Session where
  fileSystem : System
  job : Job
  observation : Observation
  body : Bytes
  turns : List Turn

def Session.route (i : Session) := WriteIdentity.observe i.fileSystem i.job i.observation
def Session.call (i : Session) (z) := prepare i.job z i.body i.turns

def run (b : Package) (i : Session) : Option (Done Frame) := do
  guard (bound b && decide (i.body.length ≤ bodyCap))
  let z ← i.route
  let c := i.call z
  ReadHelpers.start b.blocks (step c) ⟨.start,[]⟩ 62

variable {b : Package} {i : Session} {z : WriteIdentity.Route} {out : Done Frame}

theorem admitted : run b i = some out ↔ b = canonical ∧ i.body.length ≤ bodyCap ∧
    ∃ z, i.route = some z ∧ out = (normal (i.call z)).done := by
  have eq : run b i = if bound b && decide (i.body.length ≤ bodyCap)
      then i.route.map (fun z => (normal (i.call z)).done) else none := by
    unfold run
    by_cases pass : (bound b && decide (i.body.length ≤ bodyCap)) = true
    · obtain ⟨same,cap⟩ := Bool.and_eq_true_iff.mp pass
      simp only [guard,pass,if_true,Option.bind_eq_bind]
      rw [exact_package.mp same]
      cases i.route with
      | none => rfl
      | some dst => exact executes _
    · simp [guard,pass]
  rw [eq]
  split
  next ok =>
    rw [Bool.and_eq_true,exact_package,decide_eq_true_eq] at ok
    simp only [Option.map_eq_some_iff,ok,true_and,eq_comm (a:=out)]
  next no =>
    rw [Bool.and_eq_true,exact_package,decide_eq_true_eq] at no
    simp only [reduceCtorEq,false_iff]
    exact fun ⟨a,d,_⟩ => no ⟨a,d⟩

theorem machine (obs : i.route = some z) :
    Relates (i.call z) (normal (i.call z)) ∧
    Stable (i.job.request i.body) (i.call z).world := by
  refine ⟨refinement _,?_⟩
  rw [Session.call,prepared]
  exact WriteIdentity.stable obs

theorem guest_report (pass : run b i = some out) :
    ∃ result, out.state.reg = .result result ∧
      WriteIdentity.assess b.parent i.fileSystem i.job i.observation i.body i.turns =
        some ⟨erase out.state.log,result.code,(i.job.input i.body).mem,(i.job.input i.body).bump⟩ := by
  obtain ⟨rfl,cap,z,obs,rfl⟩ := admitted.mp pass
  have rel := (machine obs).1
  have eq : erase (normal (i.call z)).log =
      WriteIdentity.journal i.job z i.body i.turns := by
    rw [rel.1,Session.call,prepared]
    rfl
  refine ⟨_,rfl,?_⟩
  simp only [Result.done,eq]
  apply WriteIdentity.returns (HostOperations.linked.mp HostOperations.Witness.accepted) cap obs
  rw [← eq,rel.1]
  exact rel.2.1

end WriteShim
