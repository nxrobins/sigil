import KvShim.Boundary

namespace KvShim
open KeyValue
open KvIdentity (Session Ticket Snapshot ready snapshot stamp)

structure Package where
  parent : KvIdentity.Package
  program : Graph

def canonical : Package := ⟨KvIdentity.Witness.subject,graph⟩

def linked (b : Package) :=
  KvIdentity.bound b.parent && decide (b.program = graph)

theorem exact_package {b} : linked b = true ↔ b = canonical := by
  cases b
  simp [linked,KvIdentity.exact_package,canonical,KvIdentity.Witness.same]

/-- Physical correspondence requires a low guest pointer and matching
    store size limit. An oversized initial memory cannot pass the latter.
    Type correctness of the exported i32 global is supplied by the caller. -/
def fits (i : Session) :=
  decide (i.input.bump < 2147483648 ∧ i.input.bump ≤ i.input.memory.length ∧
    i.input.memory.length ≤ i.service.resource.budget ∧
    i.service.resource.budget ≤ 1073741824)

def prepared (i : Session) := ready i.context i.request && fits i

/-- A retained observation is a block prefix and exactly the tickets
    produced by it. The supplied program must also finish at its budget.
    No production caller or external program supplies the executable. -/
def inspect (b : Package) (i : Session) (vs : List Visit) (log : List Ticket) : Option Snapshot := do
  guard (linked b && prepared i)
  let result ← execute b.program i ⟨false,false,false⟩ bound
  guard (vs.isPrefixOf result.path && decide (log = stamp i.disk (current i vs)))
  return snapshot i (current i vs)

variable {b : Package} {i : Session} {vs : List Visit} {log : List Ticket} {y : Snapshot}

theorem acceptance : inspect b i vs log = some y ↔
    b = canonical ∧ prepared i = true ∧ vs <+: path i ∧
    log = stamp i.disk (current i vs) ∧ y = snapshot i (current i vs) := by
  by_cases ok : b = canonical
  · subst b
    have good := exact_package.mpr rfl
    simp only [inspect,good,Bool.true_and,show canonical.program = graph from rfl,completed,
      guard,Option.bind_eq_bind,expected]
    split
    next h =>
      simp only [Option.bind_some]
      split
      next h2 =>
        simp only [Bool.and_eq_true,List.isPrefixOf_iff_prefix,decide_eq_true_eq] at h2
        simp [h,h2.1,h2.2,eq_comm]
      next h2 =>
        simp only [Bool.and_eq_true,List.isPrefixOf_iff_prefix,decide_eq_true_eq] at h2
        change (none : Option Snapshot) = some y ↔ _
        simp only [reduceCtorEq,false_iff]
        exact fun witness => h2 ⟨witness.2.2.1,witness.2.2.2.1⟩
    next h => simp [h, failure]
  · have off : linked b = false := by simp [←Bool.not_eq_true,exact_package,ok]
    simp [inspect,off,ok,guard,failure]

theorem inherits (ok : inspect b i vs log = some y) :
    KvIdentity.inspect b.parent i log = some y := by
  obtain ⟨rfl,valid,sub,rfl,rfl⟩ := acceptance.mp ok
  exact KvIdentity.acceptance.mpr ⟨KvIdentity.Witness.same,(Bool.and_eq_true_iff.mp valid).1,
    _,(current_prefix sub).1,rfl,rfl⟩

theorem settled (ok : inspect b i vs log = some y) :
    (y.returned = some i.result.code ↔ vs = path i) ∧
    (y.returned = none ↔ vs ≠ path i) := by
  obtain ⟨_,_,sub,_,rfl⟩ := acceptance.mp ok
  by_cases done : vs = path i
  · simp [snapshot,done,current]
  · simp [snapshot,mt (current_prefix sub).2.mp done,done]

theorem progress (ok : linked b = true) (p : prepared i = true) (h) :
    execute b.program i h bound = some (expected i h) ∧
    i.guestRun b.parent = some i.result ∧
    inspect b i (path i) i.tickets = some (snapshot i i.result.journal) := by
  rw [exact_package] at ok
  subst b
  have accept := KvIdentity.complete (i:=i) KvIdentity.Witness.accepted (Bool.and_eq_true_iff.mp p).1
  refine ⟨completed ..,accept.2.1,acceptance.mpr ⟨rfl,p,List.prefix_refl _,?_,?_⟩⟩ <;>
    simp [current,KvIdentity.Session.tickets]

end KvShim
