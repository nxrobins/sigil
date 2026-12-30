import KvIdentity.Tickets
import WriteShim.Witness

namespace KvIdentity
open KeyValue

structure Package where
  parent : WriteShim.Package
  usage : Octets

def canonical : Package := ⟨WriteShim.Witness.subject,table⟩
def bound (b : Package) := WriteShim.bound b.parent && decide (b.usage = table)
def trio (b : Package) := b.parent.parent.joint.store

theorem exact_package {b} : bound b = true ↔ b = canonical := by
  simp only [bound,Bool.and_eq_true,WriteShim.exact_package,decide_eq_true_eq]
  cases b
  simp [canonical,WriteShim.Witness.same]

theorem checked {b} (ok : bound b = true) : check (trio b) = true := by
  obtain ⟨parent,_⟩ := Bool.and_eq_true_iff.mp ok
  have earlier := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp parent).1).1
  exact (HostOperations.linked.mp earlier).models.checked.store

structure Session where
  context : Context
  disk : Disk
  method : Kind
  input : Input
  ptr : Int32
  len : Int32
  service : Service

def Session.request (i : Session) := call i.method i.input i.ptr i.len
def Session.result (i : Session) :=
  run i.context.policy i.request i.service (view i.disk)

def Session.tickets (i : Session) := stamp i.disk i.result.journal

def Session.guestRun (i : Session) (b : Package) :=
  invoke ((trio b).image i.method) i.method i.input i.ptr i.len
    i.context.policy i.service (view i.disk)

structure Snapshot where
  disk : Disk
  memory : Input
  returned : Option Int

def snapshot (i : Session) (j : Journal) : Snapshot :=
  ⟨applyLog i.disk j,guest i.input j,if j = i.result.journal then some i.result.code else none⟩

/-- Check internal evidence only. A pending prefix does not establish
    return, cancellation, durability or authority to issue a request. -/
def inspect (b : Package) (i : Session) (log : List Ticket) : Option Snapshot := do
  guard (bound b && ready i.context i.request && log.isPrefixOf i.tickets)
  return snapshot i (log.map Ticket.event)

variable {b : Package} {i : Session} {log : List Ticket} {y : Snapshot}

theorem acceptance : inspect b i log = some y ↔ b = canonical ∧
    ready i.context i.request = true ∧
    ∃ j, j <+: i.result.journal ∧ log = stamp i.disk j ∧ y = snapshot i j := by
  simp only [inspect,guard,Option.bind_eq_bind]
  split
  next yes =>
    simp only [Bool.and_eq_true,exact_package,List.isPrefixOf_iff_prefix,Session.tickets,
      all_cuts] at yes
    obtain ⟨⟨ok,rdy⟩,j,sub,rfl⟩ := yes
    simp only [Option.bind_some,pure,Option.some.injEq,recover,ok,rdy,true_and]
    constructor
    · intro eq; exact ⟨j,sub,rfl,eq.symm⟩
    · rintro ⟨k,_,same,rfl⟩
      have eq := congrArg (List.map Ticket.event) same
      rw [recover,recover] at eq
      rw [eq]
  next no =>
    simp only [Bool.and_eq_true,exact_package,List.isPrefixOf_iff_prefix,Session.tickets,
      all_cuts] at no
    change (none : Option Snapshot) = some y ↔ _
    simp only [reduceCtorEq,false_iff]
    exact fun ⟨a,r,j,h,t,_⟩ => no ⟨⟨a,r⟩,j,h,t⟩

theorem complete {b i} (ok : bound b = true) (rdy : ready i.context i.request = true) :
    inspect b i i.tickets = some (snapshot i i.result.journal) ∧
    i.guestRun b = some i.result ∧
    (snapshot i i.result.journal).returned = some i.result.code :=
  ⟨acceptance.mpr ⟨exact_package.mp ok,rdy,_,List.prefix_refl _,rfl,rfl⟩,
    exact_result (checked ok) ..,by simp [snapshot]⟩

theorem settled (accepted : inspect b i log = some y) :
    (y.returned = some i.result.code ↔ log = i.tickets) ∧
    (y.returned = none ↔ log ≠ i.tickets) := by
  obtain ⟨_,_,j,_,rfl,rfl⟩ := acceptance.mp accepted
  have eq : stamp i.disk j = i.tickets ↔ j = i.result.journal := by
    constructor
    · intro e; simpa only [Session.tickets,recover] using congrArg (List.map Ticket.event) e
    · rintro rfl; rfl
  by_cases full : j = i.result.journal <;> simp [snapshot,eq,full]
  rfl

end KvIdentity
