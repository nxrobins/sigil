import WorkerLease.Durable

namespace WorkerLease
open Functional.Wasm hiding Bytes Request header
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue
open WorkerStream

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- A candidate dispatch interval for one attempt. The other operations
    may include retirement, probes and other readers leaving. The two
    readbacks are at the entry and post-dispatch lease checks. -/
structure Window where
  id : Nat
  arrival : List Op
  atGuard : Slot
  before : List Op
  initial : Slot
  first : Readback
  during : List Op
  final : Slot
  last : Readback
  after : List Op
  out : Slot

namespace Window
variable (w : Window) (key gen : Nat)

def enter := advance w.atGuard (.second w.id)
def start := advance w.initial (.probe w.id (w.first.good key gen))
def finish := advance w.final (.probe w.id (w.last.good key gen))

def other (id : Nat) : Op → Bool
  | .upgrade i | .first i | .lock i | .poisoned i | .second i | .probe i _ | .leave i =>
    i != id
  | _ => true

/-- These are executable equalities on lock actions. Neither an abstract
    deployment path nor an abstract reader token is an input. -/
structure Recorded : Prop where
  reach : replay {} w.arrival = some w.atGuard
  guard : enabled w.atGuard (.second w.id) = true
  beforeRun : replay w.enter w.before = some w.initial
  duringRun : replay (w.start key gen) w.during = some w.final
  afterRun : replay (w.finish key gen) w.after = some w.out
  others : (w.before ++ w.during ++ w.after).all (other w.id) = true

theorem kept (h : w.Recorded key gen) : Op.leave w.id ∉ w.before ++ w.during ++ w.after := by
  intro mem
  have := List.all_eq_true.mp h.others _ mem
  simp [other] at this

def observe (e : Conditions) : Conditions :=
  {e with
    reader := enabled w.atGuard (.second w.id) && accepting w.atGuard.mode
    initialLease := check w.initial w.first key gen
    finalLease := check w.final w.last key gen}

def steps : List Op :=
  w.arrival ++ .second w.id :: (w.before ++ .probe w.id (w.first.good key gen) ::
    (w.during ++ .probe w.id (w.last.good key gen) :: w.after))

end Window

variable {w : Window} {key : Nat} {d : Endpoint} {e : Conditions}

theorem entered (ok : (w.observe key (generation d) e).reader = true) :
    holds d w.id (project d w.enter) := by
  simp [Window.observe] at ok
  cases h : w.atGuard.mode <;>
    simp [h,accepting,Window.enter,advance,holds,project] at ok ⊢

theorem owns_probe {s : Slot} {i good} (own : holds d i (project d s)) :
    holds d i (project d (advance s (.probe i good))) ∧ enabled s (.probe i good) = true := by
  constructor
  · cases h : s.mode <;> simp [project,holds,advance,h] at own ⊢ <;> exact own
  · simpa [enabled] using (live_reader own).1

theorem interval (recorded : w.Recorded key (generation d))
    (ok : (w.observe key (generation d) e).reader = true) :
    replay {} (w.steps key (generation d)) = some w.out ∧
    holds d w.id (project d w.initial) ∧ holds d w.id (project d w.final) ∧
    holds d w.id (project d w.out) := by
  have keep := Window.kept _ _ _ recorded
  simp only [List.mem_append,not_or] at keep
  have first := retained (entered ok) recorded.beforeRun keep.1.1
  have start := owns_probe (good := w.first.good key (generation d)) first
  have last := retained start.1 recorded.duringRun keep.1.2
  have finish := owns_probe (good := w.last.good key (generation d)) last
  have done := retained finish.1 recorded.afterRun keep.2
  refine ⟨?_,first,last,done⟩
  exact append_iff.mpr ⟨_,recorded.reach,cons_iff.mpr ⟨recorded.guard,
    append_iff.mpr ⟨_,recorded.beforeRun,cons_iff.mpr ⟨start.2,
      append_iff.mpr ⟨_,recorded.duringRun,cons_iff.mpr ⟨finish.2,recorded.afterRun⟩⟩⟩⟩⟩⟩

theorem concurrent_loss {xs ys i} (recorded : w.Recorded key (generation d))
    (cut : w.during = xs ++ .probe i false :: ys) (c : Call) (g : Grants)
    (begun : beginCall d.frozen c g (w.observe key (generation d) e) = none)
    (reply : Observation Bytes) :
    (decideCall d c g (w.observe key (generation d) e) reply).decision = .refused .assumptions := by
  have failed : w.final.failed = true := failure_seen (i := i) (xs := xs) (ys := ys)
    (cut ▸ recorded.duringRun)
  apply final_lease_wins _ begun
  simp [Window.observe,check,failed]

end WorkerLease
