import SourceShim.Trace
import KvShim.Witness

namespace SourceShim
open HostSources
open KeyValue (Input)

structure Package where
  parent : KvShim.Package
  program : Graph

def canonical : Package := ⟨KvShim.Witness.subject,graph⟩

def linked (b : Package) := KvShim.linked b.parent && decide (b.program = graph)
def joint (b : Package) := b.parent.parent.parent.parent.joint
def images (b : Package) := (joint b).sources

theorem exact_package {b} : linked b = true ↔ b = canonical := by
  cases b
  simp [linked,KvShim.exact_package,canonical,KvShim.Witness.same]

theorem inherited {b} (ok : linked b = true) : HostEffects.Valid (joint b) := by
  have parent := (Bool.and_eq_true_iff.mp ok).1
  have kv := (Bool.and_eq_true_iff.mp parent).1
  have shim := (Bool.and_eq_true_iff.mp kv).1
  have earlier := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp shim).1).1
  exact (HostOperations.linked.mp earlier).models.checked

theorem checked {b} (ok : linked b = true) : check (images b) = true :=
  (inherited ok).sources

theorem time_complete (g w) : timeReading graph g w bound = some (clock g w) := by
  rw [time_exact]
  have ok := budget (timePlan g w).1 bound
  rw [(executes _).1] at ok
  split
  · rfl
  · rename_i h
    unfold timePath at h
    rw [if_neg h] at ok
    contradiction

/-- The fixed clock guest allocates after the host has returned.
    The two-draw guest discards the first code even when it is negative. -/
def execute (b : Package) (t : Tool) (g : Grants) (i : Input) (p n : Int32)
    (w : Wall) (u v : Service) : Option Outcome := do
  guard (linked b)
  if !valid g then return .invalid
  let k := selected g.random
  match t with
  | .clock =>
    let reading ← timeReading b.program g w bound
    let (es,z) ← Stamp.run p.toUInt32.toUInt64 n.toUInt32.toUInt64
      reading.raw.toUInt64 (UInt32.ofNat i.bump)
    return .time (allocate i v.resource reading es z)
  | .draw =>
    return .random (answer [] (← runDraw b.program k i v n bound))
  | .next =>
    let y ← runDraw b.program k i u 1 bound
    let now := resolve (cached y.next) (g.random.any Option.isNone)
    return .random (answer [y] (← runDraw b.program now y.after v n bound))

theorem recheck (g : Grants) (i u) :
    let one := draw (selected g.random) i u 1
    resolve (cached one.next) (g.random.any Option.isNone) = one.next :=
  at_use g i [(1,u)]

theorem refinement {b} (ok : linked b = true) (t g i p n w u v) :
    execute b t g i p n w u v = call (images b) t g i p n w u v := by
  have prog := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
  have again := recheck g i u
  simp only [precedence] at again
  cases t <;> simp [execute,ok,prog,guard,call,identifies (checked ok),
    invoke.eq_def,precedence,time_complete,completed,again,runClock,single,double]
  cases Stamp.run p.toUInt32.toUInt64 n.toUInt32.toUInt64 (clock g w).raw.toUInt64
    (UInt32.ofNat i.bump) <;> rfl

theorem refusal {b} (bad : linked b = false) (t g i p n w u v) :
    execute b t g i p n w u v = none := by simp [execute,guard,bad]

theorem invalid_grants {b g} (ok : linked b = true) (bad : valid g = false) (t i p n w u v) :
    execute b t g i p n w u v = some .invalid := by
  rw [refinement ok,refused (checked ok) bad]

theorem required {b} (ok : linked b = true) :
    Meets (images b) ∧ Required (images b) ∧
    ∀ t g i p n w u v, execute b t g i p n w u v = call (images b) t g i p n w u v :=
  ⟨sound (checked ok),sufficient (checked ok),refinement ok⟩

end SourceShim
