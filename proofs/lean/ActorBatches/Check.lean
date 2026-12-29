import ActorBatches.Compare

namespace ActorBatches
open ActorTransfer
open ActorCounter (modulus)

/-- Private coordinator evidence. The workload, service order, request
    boundaries and client positions are indispensable even for identical
    payloads and batches with no visible events. -/
structure Evidence where
  workload : Plan
  calls : List Call
  receipts : List Receipt
  final : Service
  log : Log
  deriving DecidableEq, Repr

def recordOf (p : Plan) (xs : List Call) (r : Service × List Receipt) : Evidence :=
  ⟨p,xs,r.2,r.1,audit (traceOf r.2)⟩

def predicted (p : Plan) (xs : List Call) := recordOf p xs (result xs)

def budget (rs : List Receipt) : Prop := (traceOf rs).length + 10 < modulus

instance (rs) : Decidable (budget rs) := by unfold budget;infer_instance

def replay (p : Plan) (xs : List Call) : Option Evidence := do
  let r ← actual xs
  if budget r.2 then return recordOf p xs r
  else none

def exactRecord (a b : Evidence) : Bool :=
  pairwise same a.workload b.workload && same a.calls b.calls &&
  pairwise equalTurn a.receipts b.receipts && equalService a.final b.final &&
  equalLog a.log b.log

theorem exact_fields (a b) : exactRecord a b = true ↔ a = b := by
  cases a;cases b
  simp [exactRecord,pairwise_iff same same_iff,pairwise_iff equalTurn same_turn,
    same_iff,same_service,same_log,and_assoc]

def agrees (a : Option Evidence) (r : Evidence) :=
  match a with
  | none => false
  | some t => exactRecord t r

theorem agrees_iff (a r) : agrees a r = true ↔ a = some r := by
  cases a <;> simp [agrees,exact_fields]

def accepts (s : Subject) (p : Plan) (xs : List Call) (r : Evidence) :=
  ActorTransfer.accepts s && xs.all fits && scan (queues p) xs && agrees (replay p xs) r

def Policy (p : Plan) (xs : List Call) :=
  xs.all fits = true ∧ Ordered p xs ∧ budget (result xs).2

theorem checked {s p xs r} : accepts s p xs r = true ↔
    s = expected ∧ Policy p xs ∧ r = predicted p xs := by
  simp only [accepts,Bool.and_eq_true,ActorTransfer.accepts,decide_eq_true_eq,one_pass,agrees_iff]
  constructor
  · rintro ⟨⟨⟨subject,fit⟩,clients⟩,ok⟩
    rw [replay,actual_exact fit] at ok
    simp only [Option.bind_eq_bind,Option.bind] at ok
    split at ok
    · next b => exact ⟨subject,⟨fit,clients,b⟩,(Option.some.inj ok).symm⟩
    contradiction
  rintro ⟨subject,⟨fit,clients,b⟩,rfl⟩
  exact ⟨⟨⟨subject,fit⟩,clients⟩,by simp [replay,actual_exact fit,b,predicted]⟩

theorem unique {s p xs r v} (a : accepts s p xs r = true) (b : accepts s p xs v = true) :
    r = v := (checked.mp a).2.2.trans (checked.mp b).2.2.symm

theorem same_inputs {s p q xs ys r} (a : accepts s p xs r = true) (b : accepts s q ys r = true) :
    p = q ∧ xs = ys := by
  have eq := (checked.mp a).2.2.symm.trans (checked.mp b).2.2
  exact ⟨congrArg Evidence.workload eq,congrArg Evidence.calls eq⟩

theorem recover_calls {s p xs r} (ok : accepts s p xs r = true) :
    r.receipts.map Receipt.request = xs ∧ r.workload = p ∧ r.calls = xs := by
  rw [(checked.mp ok).2.2]
  exact ⟨(compose born xs).2.1,rfl,rfl⟩

def lower (r : Evidence) : Report :=
  ⟨readyHost,script r.receipts,r.final,traceOf r.receipts,r.log⟩

/-- The same descriptor, inner module and exact actor proof apply to
    the uninterrupted single-command expansion of the whole schedule. -/
theorem refinement {s p xs r} (ok : accepts s p xs r = true) :
    check s (script r.receipts) (lower r) = true := by
  obtain ⟨rfl,⟨fit,_,bound⟩,rfl⟩ := checked.mp ok
  have eq := (compose born xs).1
  have valid := (inputs born fit).1
  let rs := (result xs).2
  have len : (traceOf rs).length = (script rs).length := by
    have h := (history born (script rs)).2.2.2
    rw [show run (install readyHost) (script rs) = ((result xs).1,traceOf rs) from eq] at h
    exact h
  change (traceOf rs).length + 10 < modulus at bound
  rw [len] at bound
  apply sound_check.mpr
  refine ⟨rfl,⟨bound,valid⟩,?_⟩
  rw [matches_contract]
  simp only [outcome,report,predicted,recordOf,lower,log_exact,result,origin,eq]

theorem limits {p xs ys} (ok : Policy p ys) (cut : xs <+: ys) : Policy p xs := by
  have h := (inside born cut).2.1.length_le
  obtain ⟨fit,order,b⟩ := ok
  refine ⟨?_,slice order cut,?_⟩
  · obtain ⟨tail,rfl⟩ := cut
    rw [List.all_append,Bool.and_eq_true] at fit
    exact fit.1
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_right h 10) b

end ActorBatches
