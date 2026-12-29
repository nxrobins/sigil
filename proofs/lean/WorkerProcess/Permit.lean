import WorkerProcess.Delivery

namespace WorkerProcess
open Functional.Wasm hiding Bytes Request header
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue WorkerStream

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-- One process-wide atomic counter. The owner ids are ghost names for
    live Rust guards. A successful compare-and-update and each fetch_sub
    occur in a single sequentially consistent order. -/
inductive PermitOp where
  | acquire (owner : Nat)
  | busy (owner : Nat)
  | release (owner : Nat)
deriving DecidableEq

structure Pool where
  count : Nat := 0
  owners : List Nat := []

def Pool.safe (s : Pool) : Prop :=
  s.owners.Nodup ∧ s.count = s.owners.length ∧ s.count ≤ 4

def obtainPermit (s : Pool) (k : Nat) : Pool :=
  ⟨s.count + 1,k :: s.owners⟩

def change (s : Pool) : PermitOp → Option Pool
  | .acquire k =>
    if k ∉ s.owners ∧ s.count < 4 then some (obtainPermit s k) else none
  | .busy k => if k ∉ s.owners ∧ ¬s.count < 4 then some s else none
  | .release k =>
    if k ∈ s.owners then some ⟨s.count - 1,s.owners.erase k⟩ else none

def schedule : Pool → List PermitOp → Option Pool
  | s,[] => some s
  | s,a::xs => (change s a).bind (fun next => schedule next xs)

theorem preserved {s t : Pool} {op} (ok : change s op = some t) (h : s.safe) : t.safe := by
  obtain ⟨uniq,size,bound⟩ := h
  cases op <;> simp only [change] at ok <;> split at ok <;> try contradiction
  · rename_i a
    cases ok
    exact ⟨List.nodup_cons.mpr ⟨a.1,uniq⟩,congrArg Nat.succ size,a.2⟩
  · cases ok
    exact ⟨uniq,size,bound⟩
  · rename_i a
    cases ok
    exact ⟨uniq.erase _,by simp [List.length_erase_of_mem a,size],Nat.le_trans (Nat.sub_le ..) bound⟩

theorem throughout {s t : Pool} {ops} (run : schedule s ops = some t) (h : s.safe) :
    t.safe := by
  induction ops generalizing s with
  | nil => cases run; exact h
  | cons a _ ih =>
    rw [schedule] at run
    cases step : change s a with
    | none => simp [step] at run
    | some u =>
      rw [step] at run
      exact ih run (preserved step h)

theorem from_empty {s ops} (history : schedule {} ops = some s) : Pool.safe s :=
  throughout history ⟨List.nodup_nil,rfl,by decide⟩

theorem held_step {s t k op} (step : change s op = some t) (owned : k ∈ s.owners)
    (other : op ≠ .release k) : k ∈ t.owners := by
  cases op <;> simp only [change] at step <;> split at step <;> try contradiction
  · cases step; exact List.mem_cons_of_mem _ owned
  · cases step; exact owned
  · rename_i j _
    cases step
    have ne : j ≠ k := fun eq => other (by rw [eq])
    exact (List.mem_erase_of_ne ne.symm).mpr owned

theorem held_during {s t k ops} (run : schedule s ops = some t) (owned : k ∈ s.owners)
    (keep : PermitOp.release k ∉ ops) : k ∈ t.owners := by
  induction ops generalizing s with
  | nil => cases run; exact owned
  | cons a _ ih =>
    rw [schedule] at run
    cases step : change s a with
    | none => simp [step] at run
    | some u =>
      rw [step] at run
      exact ih run (held_step step owned (fun eq => keep (by simp [eq])))
        (fun h => keep (List.mem_cons_of_mem _ h))

theorem saturated {s : Pool} {k} (h : s.safe) (fresh : k ∉ s.owners) :
    change s (.busy k) = some s ↔ s.count = 4 := by
  have := h.2.2
  simp [change,fresh]
  omega

/-- The interval begins at the atomic acquisition attempt. No guard
    ownership is assumed. Successful paths replay every intervening
    operation on the same pool and then derive the unique release. -/
structure Interval where
  id : Nat
  prior : List PermitOp
  initial : Pool
  during : List PermitOp
  last : Pool

def Interval.Recorded (i : Interval) : Prop :=
  schedule {} i.prior = some i.initial ∧ i.id ∉ i.initial.owners ∧
  (i.initial.count < 4 →
    schedule (obtainPermit i.initial i.id) i.during = some i.last ∧
      PermitOp.release i.id ∉ i.during)

def Interval.Held (i : Interval) : Prop :=
  i.initial.safe ∧ i.initial.count < 4 ∧
  change i.initial (.acquire i.id) = some (obtainPermit i.initial i.id) ∧
  (∀ xs mid, xs <+: i.during → schedule (obtainPermit i.initial i.id) xs = some mid →
    mid.safe ∧ i.id ∈ mid.owners) ∧ i.last.safe ∧ i.id ∈ i.last.owners ∧
  ∃ out, change i.last (.release i.id) = some out ∧ out.safe ∧
    out.count + 1 = i.last.count ∧ i.id ∉ out.owners ∧
    change out (.release i.id) = none

theorem held {i : Interval} (recorded : i.Recorded) (available : i.initial.count < 4) :
    i.Held := by
  obtain ⟨prior,fresh,rest⟩ := recorded
  obtain ⟨through,keep⟩ := rest available
  have ok := from_empty prior
  have acquire : change i.initial (.acquire i.id) = some (obtainPermit i.initial i.id) := by
    simp [change,fresh,available]
  have started := preserved acquire ok
  have mine : i.id ∈ (obtainPermit i.initial i.id).owners := by simp [obtainPermit]
  have last := throughout through started
  have live := held_during through mine keep
  refine ⟨ok,available,acquire,?_,last,live,?_⟩
  · intro xs mid pre path
    exact ⟨throughout path started,held_during path mine (fun mem => keep (pre.mem mem))⟩
  · let out : Pool := ⟨i.last.count - 1,i.last.owners.erase i.id⟩
    have release : change i.last (.release i.id) = some out := by simp [change,live,out]
    have gone : i.id ∉ out.owners := last.1.not_mem_erase
    have positive : 0 < i.last.count := by
      rw [last.2.1]
      exact List.length_pos_of_mem live
    exact ⟨out,release,preserved release last,Nat.sub_add_cancel positive,gone,by simp [change,gone]⟩

/-- Link the atomic history to the modeled installation and the call.
    These are observations at the same process-wide counter, not limits
    on the lifetime of descendants after a failed cleanup. -/
def Interval.span (i : Interval) :=
  i.prior ++ [.acquire i.id] ++ i.during ++ [.release i.id]

def Allocated (a : WorkerStartup.Entry) (e : Conditions) (boot use : Interval) : Prop :=
  boot.Recorded ∧ use.Recorded ∧ boot.span <+: use.prior ∧ a.dispatch.active = boot.initial.count ∧
    e.permit = decide (use.initial.count < 4)

theorem allocated {a : WorkerStartup.Entry} {t : Approval.Context} {d : Endpoint}
    {p : Program} {z nonce : Digest} {u child : Run} {w : WorkerLease.Window}
    {e : Conditions} {c : Call} {g : Grants} {ns answer} {boot use : Interval}
    (observed : Allocated a e boot use)
    (yes : WorkerStartup.invoke a t d p z u w e c g nonce child ns = .returned answer) :
    boot.Held ∧ use.Held := by
  obtain ⟨installed,called,_,active,permit⟩ := observed
  obtain ⟨issued,_⟩ := invocation_bytes yes
  obtain ⟨_,_,launch,_,_⟩ := (WorkerStartup.run_iff ..).mp issued
  have room := (WorkerStartup.launched launch).2.1
  unfold WorkerStartup.invoke at yes
  rw [issued] at yes
  obtain ⟨_,_,_,_,free⟩ := (began ..).mp ((accepted ..).mp yes).1.1
  have passed : e.permit = true := free
  exact ⟨held installed (active ▸ room),held called (of_decide_eq_true (permit.symm.trans passed))⟩

def filled := [PermitOp.acquire 0,.acquire 1,.acquire 2,.acquire 3]
def drainFour := [PermitOp.release 0,.release 1,.release 2,.release 3]

theorem four_held :
    schedule {} (filled ++ [.busy 4]) = some ⟨4,[3,2,1,0]⟩ ∧
    schedule {} (filled ++ [.acquire 4]) = none ∧
    schedule {} (filled ++ [.busy 4] ++ drainFour ++ [.acquire 5,.release 5]) = some {} := by
  exact ⟨rfl,rfl,rfl⟩

theorem full_refuses {a : WorkerStartup.Entry} {t : Approval.Context} {d : Endpoint}
    {p : Program} {z nonce : Digest} {u child : Run} {w : WorkerLease.Window}
    {e : Conditions} {c : Call} {g : Grants} {ns : Nat} {boot use : Interval}
    (observed : Allocated a e boot use) (full : use.initial.count = 4) :
    ∃ why, WorkerStartup.invoke a t d p z u w e c g nonce child ns = .refused why := by
  cases result : WorkerStartup.invoke a t d p z u w e c g nonce child ns with
  | refused why => exact ⟨why,rfl⟩
  | returned answer => exact (Nat.not_lt.mpr (Nat.le_of_eq full.symm) (allocated observed result).2.2.1).elim

end WorkerProcess
