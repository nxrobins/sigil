import WorkerLaunch.Serial

namespace WorkerLaunch
open Functional.Wasm hiding Bytes Request header invoke
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue WorkerStream WorkerProcess
open WorkerStartup

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-- A finite observation of the extra part of transport. No observation
    can modify a certificate, frame, setup, policy, grant or reply. A
    pending prefix projects to no spawn, without predicting a return. -/
structure AttemptLog where
  retries : List Nat
  last : FinalTry

def test (x : AttemptLog) (u : Path) :=
  check u.image.launchTime x.retries x.last

def guarded (x : AttemptLog) (u : Path) : Path :=
  match test x u with
  | .acquired => u
  | .late => {u with image := {u.image with launchTime := wall, spawned := false}}
  | _ => {u with image := {u.image with spawned := false}}

theorem unchanged {x u} (ok : test x u = .acquired) : guarded x u = u := by
  simp [guarded,ok]

theorem must_claim {x u} (ok : (guarded x u).image.spawned = true) :
    test x u = .acquired := by
  cases e : test x u <;> simp_all [guarded]

theorem no_child {x u} (stop : test x u ≠ .acquired) (p : Program) (frame : Bytes) :
    (inspect p (guarded x u) frame).cleanup = [] ∧
    (inspect p (guarded x u) frame).queries = [] := by
  apply unlaunched
  right
  exact fun ok => stop (must_claim ((launch_iff ..).mp ok).2.2.2.2.2.2.2.2)

def Timely (x : AttemptLog) (u : Path) : Prop :=
  ∃ t v, x.last = .free t v ∧ ReadyAt u.image.launchTime x.retries t v ∧
    u.image.launchTime + x.retries.length * gap ≤ t ∧ t ≤ v ∧ v < wall ∧
    x.retries.length < 10000

theorem timely_iff (x u) : test x u = .acquired ↔ Timely x u := by
  constructor
  · intro ok
    obtain ⟨t,v,eq,ready⟩ := (accepted_iff ..).mp ok
    obtain ⟨bound,mid,lt⟩ := spent ready
    exact ⟨t,v,eq,ready,bound,mid,lt,(bounded ok).2⟩
  · rintro ⟨t,v,eq,ready,_⟩
    exact (accepted_iff ..).mpr ⟨t,v,eq,ready⟩

variable {a : Entry} {t : Approval.Context} {d : Endpoint} {p : Program}
  {z nonce : Digest} {u child : Path} {x y : AttemptLog}
  {w : WorkerLease.Window} {e : Conditions} {c : Call} {g : Grants}
  {ns : Nat} {answer : Reply}

/-- The guarded service returns precisely the old answer with two timely
    admissions. All other observations, including final clocks, stay fixed. -/
theorem returns_iff :
    WorkerStartup.invoke a t d p z (guarded x u).run w e c g nonce (guarded y child).run ns =
      .returned answer ↔
    Timely x u ∧ Timely y child ∧
      WorkerStartup.invoke a t d p z u.run w e c g nonce child.run ns = .returned answer := by
  constructor
  · intro yes
    obtain ⟨installed,call⟩ := invocation_bytes yes
    have i := ((exchange_iff ..).mp (installation installed)).1.image
    have j := ((exchange_iff ..).mp call).1.image
    have first := must_claim (x := x) (u := u) i.2.2.2.2.2.2.2.2
    have next := must_claim (x := y) (u := child) j.2.2.2.2.2.2.2.2
    rw [unchanged first,unchanged next] at yes
    exact ⟨(timely_iff ..).mp first,(timely_iff ..).mp next,yes⟩
  · rintro ⟨first,next,yes⟩
    rwa [unchanged ((timely_iff ..).mpr first),unchanged ((timely_iff ..).mpr next)]

theorem refused (bad : ¬Timely x u ∨ ¬Timely y child) (a t d p z w e c g nonce ns) :
    ∃ why, WorkerStartup.invoke a t d p z (guarded x u).run w e c g nonce
        (guarded y child).run ns = .refused why := by
  cases eq : WorkerStartup.invoke a t d p z (guarded x u).run w e c g nonce
      (guarded y child).run ns with
  | refused why => exact ⟨why,rfl⟩
  | returned ans =>
    obtain ⟨h,j,_⟩ := returns_iff.mp eq
    exact (bad.elim (fun b => b h) (fun b => b j)).elim

end WorkerLaunch
