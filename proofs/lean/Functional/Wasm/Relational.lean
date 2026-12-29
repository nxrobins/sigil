import Functional.Wasm.Public

namespace Functional.Wasm.Security
open Spec Spec.Context Spec.Instantiation

open Catalogue

/-- The scheduled view contains raw control, including pending code and
    the continuation stack. It also exposes the effective load address,
    import lookup, outstanding reference and argument, results and
    all cooperative charges. No host or JIT internals are projected. -/
structure RawView where
  machine : Machine
  active : Command
  pending : Context.Request
  refused : Bool
  output : Option (Array UInt8)

def rawView (xs : Array UInt8) (m : Machine) : RawView :=
  ⟨m,current m,(readout m).2,(readout m).1.refused,
    match m.phase with
    | .done (.returned v) => unpackResult xs v
    | _ => none⟩

/-- Instruction costs are observed at instruction boundaries, separately
    from the raw nested clock. The full control carries operands and locals. -/
structure EngineView where
  control : Control
  charge : Nat
  saves : Bool
  flushes : Bool
  checksLoop : Bool
  meter : Meter

def engineView (s : Subject) (xs : Array UInt8) (b i : Nat) : EngineView :=
  let pc := (wasm s xs b i).pc
  ⟨pc,costOf pc,save pc,flush pc,loopCheck pc,meterAt s xs b i⟩

/-- Agreement of two views alone would also hold for a constant
    observer. Check every field against the underlying execution. -/
def RawExact (xs : Array UInt8) (m : Machine) : Prop :=
  let v := rawView xs m
  v.machine = m ∧ v.active = current m ∧ v.pending = (readout m).2 ∧
    v.refused = (readout m).1.refused ∧
    v.output = match m.phase with
      | .done (.returned word) => unpackResult xs word
      | _ => none

theorem raw_exact (xs : Array UInt8) (m : Machine) : RawExact xs m :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

def EngineExact (s : Subject) (xs : Array UInt8) (b i : Nat) : Prop :=
  let v := engineView s xs b i
  let q := wasm s xs b i
  Wasm.launch xs (body s) b i = some (q,v.meter) ∧
    v.control = q.pc ∧ v.charge = costOf q.pc ∧ v.saves = save q.pc ∧
    v.flushes = flush q.pc ∧ v.checksLoop = loopCheck q.pc ∧
    (i < nWasm xs →
      let next := (engineView s xs b (i+1)).meter
      next.total = v.meter.total + v.charge ∧
      (v.saves = true → next.saved = next.total) ∧
      (v.flushes = true → next.pending = 0))

theorem engine_exact {s xs b} (safe : EngineSafe s xs b) (i : Nat) (hi : i ≤ nWasm xs) :
    EngineExact s xs b i := by
  obtain ⟨runs,_,_,_,_,step⟩ := safe i hi
  exact ⟨runs,rfl,rfl,rfl,rfl,rfl,step⟩

theorem trace_extends (path : Nat → Machine) (i : Nat) :
    ∃ more, publicTrace path (i+1) = publicTrace path i ++ more := by
  have eq : ∃ fresh, packets (path i) (path (i+1)) = fresh ++ outstanding (path i) := by
    cases h : current (path i) with
    | invoke a vs =>
      refine ⟨[if (path i).credit = 0 then .refused else .payment],?_⟩
      rw [packets,outstanding,h]
      rfl
    | _ => exact ⟨packets (path i) (path (i+1)),by simp [outstanding,h]⟩
  obtain ⟨fresh,link⟩ := eq
  refine ⟨(outstanding (path (i+1)) ++ fresh).reverse,?_⟩
  rw [publicTrace,publicTrace,journal,link]
  simp [List.reverse_append,List.append_assoc]

structure Observations (s : Subject) (xs : Array UInt8) (b : Nat) (out : Config) : Prop where
  charges : ∀ i ≤ nWasm xs, EngineExact s xs b i
  raw : ∀ path n, RunsByRules s xs b path n → ∀ i ≤ n, RawExact xs (path i)
  extendsBy : ∀ path n, RunsByRules s xs b path n → ∀ i < n,
    ∃ more, publicTrace path (i+1) = publicTrace path i ++ more
  pending : ∀ path n, RunsByRules s xs b path n → ∀ a vs, current (path n) = .invoke a vs →
    publicTrace path n = (journal path n).reverse ++ [.request 0 (some (.i32 1))]
  terminal : ∀ path n, RunsByRules s xs b path n → Halted (staged (body s) xs) (path n) →
    publicTrace path n = (finishedPackets (Schedule.wasmNotice out)).reverse

theorem observations {s w req xs b} (a : Authority s w req xs b) :
    Observations s xs b (expected s xs b) := by
  refine ⟨engine_exact a.engine,fun _ _ _ _ _ => raw_exact _ _,
    fun path _ _ i _ => trace_extends path i,?_,?_⟩
  · intro path n p addr vs call
    obtain ⟨rfl,tail,rfl⟩ := pending a.model.rules a.model.refusals.1 p call
    rw [publicTrace,outstanding,call,List.reverse_append]
    rfl
  · intro path n p stop
    obtain ⟨_,_,_,_,_,finish⟩ := a.model.rules.executions _ _ p
    rw [publicTrace,path_journal p (a.every _ _ p) n (Nat.le_refl _),(finish stop).2]
    cases s with
    | echo => rfl
    | line =>
      rw [expected,answer]
      split <;> rfl

theorem pending_observation (m : Machine) :
    outstanding m = match (readout m).2 with
      | some (a,vs) => [.request a vs.head?]
      | none => [] := by
  have inside (t : Term) :
      (match command t with
        | .invoke a vs => [Packet.request a vs.head?]
        | _ => []) =
      match (signals t).2 with
        | some (a,vs) => [.request a vs.head?]
        | none => [] := by
    induction t with
    | label _ _ ih => exact ih
    | plain vs c =>
      cases c with
      | op i k =>
        cases i <;> first | rfl | skip
        cases vs with
        | nil => rfl
        | cons v vs => cases v <;> rfl
      | _ => rfl
    | _ => rfl
  rcases m with ⟨phase,credit,events⟩
  cases phase with
  | frame _ t => exact inside t
  | done r => cases r <;> rfl
  | invalid => rfl

theorem same_trace {s xs b left right n}
    (l : RunsByRules s xs b left n) (r : RunsByRules s xs b right n)
    (sl : SafePath s xs b left n) (sr : SafePath s xs b right n)
    (j : Nat) (hj : j ≤ n) : publicTrace left j = publicTrace right j := by
  have obs := common_observations l r j hj
  rw [publicTrace,publicTrace,path_journal l sl _ hj,path_journal r sr _ hj,
      pending_observation,pending_observation,obs]

theorem chosen_subject {s t w req req'} (l : Accepts s w req) (r : Accepts t w req') :
    s = t := by
  have x := (Wasm.checked l.1).2.2.2.1
  have y := (Wasm.checked r.1).2.2.2.1
  have eq := Option.some.inj (x.symm.trans y)
  have injective (u v : Subject) : body u = body v → u = v := by
    cases u <;> cases v
    · exact fun _ => rfl
    · rename_i layout
      cases layout <;> decide +kernel
    · rename_i layout
      cases layout <;> decide +kernel
    · rename_i a b
      cases a <;> cases b <;> decide +kernel
  exact injective s t eq

/-- The comparison concerns guest executions from the same exact
    program with equal Public input and starting credit. No SecretCT
    payloads, external streams or authorized releases are admitted.
    The control choices are public scheduling inputs, not guessed
    equalities between the observations to be proved. -/
structure PrefixPair (s t : Subject) (xs ys : Array UInt8) (b c : Nat)
    (left right : Nat → Machine) (n : Nat) : Prop where
  regardless : ∀ i ≤ n, readout (left i) = readout (right i) ∧
    publicTrace left i = publicTrace right i
  funded : need s xs ≤ b → ∀ i ≤ n, rawView xs (left i) = rawView ys (right i)
  scheduled : Matched (staged (body s) xs) left right n →
    ∀ i ≤ n, rawView xs (left i) = rawView ys (right i) ∧
      ∀ ch, Enabled (staged (body s) xs) (left i) ch ↔ Enabled (staged (body t) ys) (right i) ch
  spent : ∀ i ≤ n, (left i).credit + debits (left i).events = b ∧
    (right i).credit + debits (right i).events = c

def Schedulable (s : Subject) (xs : Array UInt8) (b : Nat) :=
  ∀ path n, RunsByRules s xs b path n →
    ∃ ch, Follows (staged (body s) xs) path n ch ∧
      ∃ replay, RunsByRules s xs b replay n ∧ Follows (staged (body s) xs) replay n ch ∧
        ∀ i ≤ n, replay i = path i

theorem every_schedule (s : Subject) (xs : Array UInt8) (b : Nat) : Schedulable s xs b := by
  intro path n p
  obtain ⟨ch,moves⟩ := schedule_total p
  exact ⟨ch,moves,replay_choices p moves⟩

structure CTAgreement (s t : Subject) (xs ys : Array UInt8) (b c : Nat) : Prop where
  initial : startAt (body s) xs b = startAt (body t) ys c ∧
    staged (body s) xs = staged (body t) ys
  inserted : ∀ i, air s xs b i = air t ys c i ∧ metered s xs b i = metered t ys c i ∧
    execute s xs b i = execute t ys c i ∧ history s xs b i = history t ys c i
  engine : ∀ i ≤ nWasm xs, engineView s xs b i = engineView t ys c i
  legal : Schedulable s xs b ∧ Schedulable t ys c
  prefixes : ∀ left right n, RunsByRules s xs b left n → RunsByRules t ys c right n →
    PrefixPair s t xs ys b c left right n

theorem ct_agreement {s t w req req' xs ys b c} (hx : xs.size ≤ 4096)
    (l : Accepts s w req) (r : Accepts t w req') (data : xs = ys) (credit : b = c)
    (a : Authority s w req xs b) (d : Authority t w req' ys c) :
    CTAgreement s t xs ys b c := by
  obtain rfl := chosen_subject l r
  subst ys c
  refine ⟨⟨rfl,rfl⟩,fun _ => ⟨rfl,rfl,rfl,rfl⟩,fun _ _ => rfl,
    ⟨every_schedule _ _ _,every_schedule _ _ _⟩,?_⟩
  intro left right n lp rp
  have sl := a.every _ _ lp
  have sr := d.every _ _ rp
  refine ⟨fun i hi => ⟨common_observations lp rp i hi,same_trace lp rp sl sr i hi⟩,
    fun paid i hi => congrArg (rawView xs) (strong_funded hx paid lp rp i hi),?_,
    fun i hi => ⟨(sl.accounts i hi).balance,(sr.accounts i hi).balance⟩⟩
  intro matched i hi
  obtain ⟨eq,enabled⟩ := matched_prefix lp rp matched i hi
  exact ⟨congrArg (rawView xs) eq,enabled⟩

theorem useful {s xs b} (r : RuleAgreement s xs b) (enough : need s xs ≤ b) :
    ∃ n ≤ 2753184, Success s xs b (history s xs b) n := by
  obtain ⟨n,le,p,_,eq⟩ := r.exists_run
  refine ⟨n,le,p,?_⟩
  rw [eq]
  cases s with
  | echo => exact ⟨_,rfl⟩
  | line l =>
    change Pilot.cost xs ≤ b at enough
    rw [expected,answer,if_pos enough]
    exact ⟨_,rfl⟩

def candidate (s : Subject) (w : Sections) (req : Wasm.Request) (xs : Array UInt8) (b : Nat) :=
  invoke s w.a0 w.a1 w.a2 w.selection w.inner w.outer req xs b

/-- Facts about checked, modeled invocations. These statements do not
    take a certificate or approve execution. Production verification,
    binding to the source, and the Public classification remain separate. -/
structure ModelSecurity (s : Subject) (w : Sections) : Prop where
  launchable :
    let cold := freshRequest w.inner.data.toList
    Accepts s w cold ∧ Accepts s w {cold with hit := some ⟨w.inner.data.toList,body s⟩}
  selected : ∀ req, select req w.inner = some (body s) →
    ∀ xs : Array UInt8, xs.size ≤ 4096 → ∀ b, b < 2^64 →
    candidate s w req xs b = some (expected s xs b,meterAt s xs b (nWasm xs)) ∧
    Authority s w req xs b ∧
    (need s xs ≤ b → ∃ n ≤ 2753184, Success s xs b (history s xs b) n)
  result : ∀ req xs b out m, candidate s w req xs b = some (out,m) →
    Authority s w req xs b ∧ out = expected s xs b ∧ m = meterAt s xs b (nWasm xs) ∧
    Observations s xs b out ∧
    ∀ path n, RunsByRules s xs b path n →
      (path n).phase ≠ .done .trap ∧ ∀ j, (path n).phase ≠ .done (.forbidden j)
  publicRuns : ∀ t z req req', contract s = contract t → select req w.inner = some (body s) →
    Accepts t z req' → ∀ xs ys : Array UInt8, xs.size ≤ 4096 → xs = ys →
    ∀ b c, b < 2^64 → c < 2^64 → PublicAgreement s t xs ys b c
  ct : ∀ t req req', select req w.inner = some (body s) → Accepts t w req' →
    ∀ xs ys : Array UInt8, xs.size ≤ 4096 → xs = ys →
    ∀ b c, b < 2^64 → b = c → CTAgreement s t xs ys b c

theorem model_security {s : Subject} {w : Sections}
    (h : check s w.a0 w.a1 w.a2 w.selection w.inner w.outer = true) : ModelSecurity s w := by
  constructor
  · have parsed : parse w.inner.data.toList = some (body s) := by
      have p := h
      simp only [check,Bool.and_eq_true,decide_eq_true_eq] at p
      exact p.1.2
    have cold := selects_fresh parsed
    exact ⟨⟨h,cold.1⟩,⟨h,cold.2⟩⟩
  · intro req sel xs hx b hb
    have ok : Accepts s w req := ⟨h,sel⟩
    have a := authority ok xs hx b hb
    exact ⟨actual_invocation ok xs hx b hb,a,useful a.model.rules⟩
  · intro req xs b out m call
    obtain ⟨a,result,meter⟩ := checked_invocation (w := w) call
    exact ⟨a,result,meter,result.symm ▸ observations a,fun _ _ p => no_bad_result a p⟩
  · intro t z req req' eq sel other xs ys hx low b c hb hc
    subst ys
    exact public_agreement hx rfl eq (authority ⟨h,sel⟩ xs hx b hb) (authority other xs hx c hc)
  · intro t req req' sel other xs ys hx low b c hb credit
    subst ys c
    exact ct_agreement hx ⟨h,sel⟩ other rfl rfl (authority ⟨h,sel⟩ xs hx b hb)
      (authority other xs hx b hb)

theorem catalogue_security {c : Contract} {w : Sections} (h : matchesContract c w = true) :
    ∃ s, contract s = c ∧ ModelSecurity s w ∧
      ∀ xs : Array UInt8, xs.size ≤ 4096 → ∀ b, b < 2^64 →
        Corresponds s w.a0 w.a1 w.a2 w.selection w.inner w.outer xs b := by
  obtain ⟨s,contractEq,accepted⟩ := (selection_iff _ _).mp h
  exact ⟨s,contractEq,model_security accepted,checked_semantics accepted⟩

end Functional.Wasm.Security
