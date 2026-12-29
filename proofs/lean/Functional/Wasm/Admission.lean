import Functional.Wasm.Binding

/- Required Public call after trusted startup and route parsing.
   The worker and OS provide outcomes, not axioms about guest behavior.
   Missing or changed fresh evidence represents worker refusal. -/
namespace Functional.Wasm.Admission

open Review Deployment Catalogue
abbrev Bytes := List UInt8

inductive Route where
  | forge | mcp | library | serve (fuel : Nat)

structure Call where
  route : Route
  supplied : Option Bytes
  input : Array UInt8
  budget : Nat

/-- The route and fixed service fuel belong to the installed handler.
    Only MCP and the library receive a presentation. -/
def routed (c : Call) : Bool :=
  match c.route, c.supplied with
  | .forge, none => true
  | .serve fuel, none => c.budget == fuel
  | .library, some text | .mcp, some text => decide (text.length ≤ 65536)
  | _, _ => false

def RouteOK (c : Call) : Prop :=
  (c.route = .forge ∧ c.supplied = none) ∨
  (c.route = .serve c.budget ∧ c.supplied = none) ∨
  ((c.route = .mcp ∨ c.route = .library) ∧ ∃ text, c.supplied = some text ∧ text.length ≤ 65536)

theorem route_iff (c : Call) : routed c = true ↔ RouteOK c := by
  rcases c with ⟨route,text,_,_⟩
  cases route <;> cases text <;> simp [routed,RouteOK]
  grind

def shown (r : Frozen) (c : Call) : Presented :=
  ⟨"pilot.sigil".toUTF8.data.toList,c.supplied.getD r.text,r.original.companion⟩

def PresentedExactly (r : Frozen) (c : Call) : Prop :=
  match c.route with
  | .forge => c.supplied = none
  | .serve fuel => c.supplied = none ∧ c.budget = fuel
  | .library | .mcp => c.supplied = some r.text ∧ r.text.length ≤ 65536

theorem presentation_iff (r : Frozen) (c : Call) (name : r.name = "pilot.sigil".toUTF8.data.toList) :
    routed c = true ∧ shown r c = r.original ↔ PresentedExactly r c := by
  rcases c with ⟨route,text,_,_⟩
  cases route <;> cases text <;> simp [routed,shown,PresentedExactly,Frozen.original,name] <;> grind

abbrev Grants := List (Fin 10 × Bytes)

inductive Reason where
  | unsupported | unproved | assumptions | rejected
deriving DecidableEq

structure Reply where
  bytes : Array UInt8
  charge : Nat
deriving DecidableEq

def expectedReply (r : Frozen) (c : Call) : Reply :=
  ⟨Catalogue.output r.policy.required c.input, Catalogue.cost r.policy.required c.input⟩

inductive Decision where
  | refused (reason : Reason)
  | returned (answer : Reply)
deriving DecidableEq

/-- Only the trusted binding supplies actual outcomes. The first two
    authorization fields distinguish reconstruction and signature checks.
    Each is repeated after a successful transport, before decoding. -/
structure Conditions where
  reader : Bool := true
  initialLease : Bool := true
  permit : Bool := true
  encoded : Bool := true
  subject : Option Reason := none
  signature : Bool := true
  nonce : Bool := true
  recheck : Option Reason := none
  signatureAgain : Bool := true
  finalLease : Bool := true
  onTime : Bool := true

/-- A failure may carry arbitrary internal diagnostic bytes. A completed
    exchange carries the child's fresh observation and a decoded reply,
    if any. The parent does not parse the snapshot from a response. -/
inductive Exchange (α : Type) where
  | failed (detail : Bytes)
  | deadline
  | frame (fresh : Option (Deployment.Snapshot α)) (answer : Option Reply)

inductive Phase where
  | route | reader | lease | preflight | capacity
  | encode | subject | signature | nonce | transport | recheck | signedAgain
  | decode | comparison | clock | complete
deriving DecidableEq

/-- A ghost checkpoint records the last attempted stage even if the
    second lease check overrides a dispatch failure. Only the decision is
    returned. No frame, diagnostic, grant or rejected output goes into it. -/
structure Trace where
  stage : Phase
  decision : Decision
deriving DecidableEq

abbrev Stop := Option (Phase × Reason)

def beginCall (r : Frozen) (c : Call) (g : Grants) (e : Conditions) : Stop :=
  if !routed c then some (.route,.rejected)
  else if !e.reader then some (.reader,.rejected)
  else if !e.initialLease then some (.lease,.assumptions)
  else if preflight r (shown r c) c.input.size c.budget g.length ≠ .proceed then
    some (.preflight,.rejected)
  else if !e.permit then some (.capacity,.assumptions)
  else none

def prepare (e : Conditions) : Stop :=
  if !e.encoded then some (.encode,.rejected)
  else if let some why := e.subject then some (.subject,why)
  else if !e.signature then some (.signature,.rejected)
  else if !e.nonce then some (.nonce,.rejected)
  else none

variable {α : Type} [DecidableEq α]

-- Compare all six execution sections as well as the full M1 record.
def same (held : Deployment.Snapshot α) : Option (Deployment.Snapshot α) → Bool
  | none => false
  | some f => decide (f.record = held.record ∧ f.version = held.version ∧
      f.evidence = held.evidence ∧ f.sections.a0 = held.sections.a0 ∧
      f.sections.a1 = held.sections.a1 ∧ f.sections.a2 = held.sections.a2 ∧
      f.sections.selection = held.sections.selection ∧ f.sections.inner = held.sections.inner ∧
      f.sections.outer = held.sections.outer)

theorem same_iff (held : Deployment.Snapshot α) (f : Option (Deployment.Snapshot α)) :
    same held f = true ↔ f = some held := by
  cases f with
  | none => simp [same]
  | some f =>
    rcases f with ⟨_,⟨_,_,_,_,_,_⟩,_,_⟩
    rcases held with ⟨_,⟨_,_,_,_,_,_⟩,_,_⟩
    simp only [same,decide_eq_true_eq,Option.some.injEq,Deployment.Snapshot.mk.injEq,Sections.mk.injEq]
    tauto

/-- Worker rejection is opaque. Only an exchange that could produce a
    successful response reaches second authorization and decoding. -/
def receive (held : Deployment.Snapshot α) (e : Conditions) : Exchange α → Stop
  | .failed _ => some (.transport,.rejected)
  | .deadline => some (.transport,.assumptions)
  | .frame f answer =>
    if !same held f then some (.transport,.rejected)
    else if let some why := e.recheck then some (.recheck,why)
    else if !e.signatureAgain then some (.signedAgain,.rejected)
    else if answer.isNone then some (.decode,.rejected)
    else none

def settle (r : Frozen) (c : Call) (e : Conditions) (x : Exchange α) (result : Stop) : Trace :=
  match result with
  | some (stage,why) => ⟨stage,.refused (if e.finalLease then why else .assumptions)⟩
  | none =>
    if !e.finalLease then ⟨.decode,.refused .assumptions⟩
    else match x with
      | .frame _ (some actual) =>
        if actual ≠ expectedReply r c then ⟨.comparison,.refused .rejected⟩
        else if !e.onTime then ⟨.clock,.refused .assumptions⟩
        else ⟨.complete,.returned actual⟩
      | _ => ⟨.decode,.refused .rejected⟩

def run (d : Publication α) (c : Call) (g : Grants) (e : Conditions) (x : Exchange α) : Trace :=
  match beginCall d.frozen c g e with
  | some (stage,why) => ⟨stage,.refused why⟩
  | none =>
    let result := match prepare e with
      | some failure => some failure
      | none => receive d.held e x
    settle d.frozen c e x result

def Ready (d : Publication α) (c : Call) (g : Grants) (e : Conditions) : Prop :=
  beginCall d.frozen c g e = none ∧ prepare e = none

theorem began (r : Frozen) (c : Call) (g : Grants) (e : Conditions) :
    beginCall r c g e = none ↔
    routed c = true ∧ e.reader = true ∧ e.initialLease = true ∧
    preflight r (shown r c) c.input.size c.budget g.length = .proceed ∧ e.permit = true := by
  simp [beginCall]; split_ifs <;> simp_all

theorem prepared (e : Conditions) :
    prepare e = none ↔ e.encoded = true ∧ e.subject = none ∧ e.signature = true ∧ e.nonce = true := by
  cases h : e.subject <;> simp [prepare,h] <;> split_ifs <;> simp_all

theorem received (held : Deployment.Snapshot α) (e : Conditions) (x : Exchange α) :
    receive held e x = none ↔
    e.recheck = none ∧ e.signatureAgain = true ∧ ∃ a, x = .frame (some held) (some a) := by
  cases x with
  | frame f a =>
    have eq := same_iff held f
    cases h : e.recheck <;> cases a <;> simp [receive,h] <;> split_ifs <;> simp_all
  | _ => simp [receive]

omit [DecidableEq α] in
theorem settled (r : Frozen) (c : Call) (e : Conditions) (x : Exchange α) (result : Stop)
    (a : Reply) :
    (settle r c e x result).decision = .returned a ↔
    result = none ∧ e.finalLease = true ∧ e.onTime = true ∧
    a = expectedReply r c ∧ ∃ f, x = .frame f (some a) := by
  cases result with
  | some p => cases p; simp [settle]
  | none =>
    cases x with
    | frame f answer =>
      cases answer <;> simp [settle] <;> split_ifs <;> simp_all
    | _ => simp [settle]; split <;> simp

theorem success (d : Publication α) (c : Call) (g : Grants) (e : Conditions)
    (x : Exchange α) (a : Reply) :
    (run d c g e x).decision = .returned a ↔
    Ready d c g e ∧ x = .frame (some d.held) (some a) ∧ e.recheck = none ∧
      e.signatureAgain = true ∧ e.finalLease = true ∧ a = expectedReply d.frozen c ∧
      e.onTime = true := by
  unfold run Ready
  cases h : beginCall d.frozen c g e with
  | some p => cases p; simp
  | none =>
    cases k : prepare e with
    | some p => simp [settled]
    | none =>
      simp only [settled,received]
      grind

omit [DecidableEq α] in
theorem dispatch_iff {d : Publication α} (valid : d.frozen.Valid) (c : Call) (g : Grants)
    (e : Conditions) :
    Ready d c g e ↔
    routed c = true ∧ e.reader = true ∧ e.initialLease = true ∧
    (g = [] ∧ c.input.size ≤ d.frozen.policy.limit ∧
      sufficient d.frozen.policy.required c.input.size ≤ c.budget ∧
      c.budget ≤ d.frozen.policy.ceiling ∧ shown d.frozen c = d.frozen.original) ∧
    e.permit = true ∧ e.encoded = true ∧ e.subject = none ∧
    e.signature = true ∧ e.nonce = true := by
  simp only [Ready,began,eligible valid,prepared,List.length_eq_zero_iff]
  tauto

omit [DecidableEq α] in
/-- This concerns the point at which the trusted worker may run,
    independently of whether the parent will deliver any result. -/
theorem worker_gate {d : Publication α} {c g e} (valid : approved d)
    (ready : Ready d c g e) {allow t}
    (trusted : e.signature = true →
      Approval.endorsed allow (Approval.message t d.frozen.policy d.frozen.digests))
    (f : Option (Deployment.Snapshot α)) (fresh : f = some d.held) :
    g = [] ∧ Approval.gate allow t d f (shown d.frozen c) c.input.size c.budget 0 := by
  have grantless := ((dispatch_iff valid.1 _ _ _).mp ready).2.2.2.1.1
  have good := ((began _ _ _ _).mp ready.1).2.2.2.1
  rw [grantless] at good
  exact ⟨grantless, trusted ((prepared _).mp ready.2).2.2.1,good,valid.2.1,fresh⟩

theorem final_lease_wins {d : Publication α} {c g e} (x : Exchange α)
    (started : beginCall d.frozen c g e = none) (lost : e.finalLease = false) :
    (run d c g e x).decision = .refused .assumptions := by
  simp only [run,started]
  generalize (match prepare e with
    | some failure => some failure
    | none => receive d.held e x) = result
  cases result with
  | some p => cases p; simp [settle,lost]
  | none => simp [settle,lost]

theorem worker_failure {d : Publication α} {c g e} (ready : Ready d c g e)
    (detail : Bytes) :
    run d c g e (.failed detail) =
      ⟨.transport,.refused (if e.finalLease then .rejected else .assumptions)⟩ := by
  simp [run,ready.1,ready.2,receive,settle]

/-- Replacing *any* nonempty grant list cannot change the outcome or
    stage reached. The later checks, worker and payloads need not agree. -/
theorem no_grants (d : Publication α) (c : Call) (g : Grants) (e : Conditions)
    (x : Exchange α) (nonempty : g ≠ []) :
    ¬ Ready d c g e ∧ run d c g e x =
      (if !routed c then ⟨.route,.refused .rejected⟩
       else if !e.reader then ⟨.reader,.refused .rejected⟩
       else if !e.initialLease then ⟨.lease,.refused .assumptions⟩
       else ⟨.preflight,.refused .rejected⟩) := by
  have nz : g.length ≠ 0 := by simpa using nonempty
  simp [Ready,run,beginCall,preflight,nz]
  split_ifs <;> simp

theorem equal_length (r : Frozen) (c : Call) (xs : Array UInt8)
    (len : xs.size = c.input.size) (g : Grants) (e : Conditions) :
    beginCall r {c with input := xs} g e = beginCall r c g e := by
  simp [beginCall,routed,shown,len]

/-- Rejected fresh evidence, diagnostic contents and rejected payloads
    are private. Deadline and decode status are public environmental
    inputs. Corresponding checks see the same public availability and
    credential status. No coupling of internal diagnostic bytes is needed. -/
inductive Paired (d : Publication α) (c : Call) : Exchange α → Exchange α → Prop where
  | failed (left right) : Paired d c (.failed left) (.failed right)
  | deadline : Paired d c .deadline .deadline
  | stale {f g} (l r) : f ≠ some d.held → g ≠ some d.held →
      Paired d c (.frame f l) (.frame g r)
  | missing : Paired d c (.frame (some d.held) none) (.frame (some d.held) none)
  | reply (a b) : (a = expectedReply d.frozen c ↔ b = expectedReply d.frozen c) →
      Paired d c (.frame (some d.held) (some a)) (.frame (some d.held) (some b))

theorem low {d : Publication α} {c : Call} {g h : Grants} {x y : Exchange α}
    (e : Conditions) (grants : g = [] ↔ h = []) (related : Paired d c x y) :
    run d c g e x = run d c h e y := by
  by_cases hg : g = []
  · rw [hg,grants.mp hg]
    unfold run
    cases beginCall d.frozen c [] e with
    | some p => cases p; rfl
    | none =>
      cases prepare e with
      | some p => cases p; rfl
      | none =>
        cases related with
        | failed | deadline | missing => rfl
        | stale l r a b =>
          have u := mt (same_iff d.held _).mp a
          have v := mt (same_iff d.held _).mp b
          simp [receive,Bool.eq_false_iff.mpr u,Bool.eq_false_iff.mpr v,settle]
        | reply a b agree =>
          by_cases ha : a = expectedReply d.frozen c
          · rw [ha,agree.mp ha]
          have hb := mt agree.mpr ha
          have eq : receive d.held e (.frame (some d.held) (some a)) =
              receive d.held e (.frame (some d.held) (some b)) := by rfl
          rw [eq]
          generalize receive d.held e (.frame (some d.held) (some b)) = stop
          cases stop with
          | some p => cases p; rfl
          | none => simp [settle,ha,hb]
  · exact (no_grants d c g e x hg).2.trans
      (no_grants d c h e y (mt grants.mpr hg)).2.symm

/-- An honest complete service has an actual successful path. The
    operator supplies a matching route, maximum fuel or any other
    sufficient budget, and a well-formed installation. -/
theorem funded {d : Publication α} (valid : d.frozen.Valid) (c : Call)
    (route : routed c = true) (presentation : shown d.frozen c = d.frozen.original)
    (size : c.input.size ≤ d.frozen.policy.limit)
    (paid : sufficient d.frozen.policy.required c.input.size ≤ c.budget)
    (ceiling : c.budget ≤ d.frozen.policy.ceiling) :
    let a := expectedReply d.frozen c
    (run d c [] {} (.frame (some d.held) (some a))).decision = .returned a := by
  apply (success _ _ _ _ _ _).mpr
  refine ⟨(dispatch_iff valid _ _ _).mpr ?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨route,rfl,rfl,⟨rfl,size,paid,ceiling,presentation⟩,rfl,rfl,rfl,rfl,rfl⟩

/-- Agreement with the returned pointer and remaining guest fuel.
    This independent statement does not use the parent comparator. -/
def Agrees (s : Subject) (c : Call) (a : Reply) : Prop :=
  ∃ v, (expected s c.input c.budget).pc = .halt (.returned v) ∧
    unpackResult c.input v = some a.bytes ∧
    (expected s c.input c.budget).fuel + a.charge = c.budget

theorem agrees {s : Subject} {w req c a} {r : Frozen}
    (ct : contract s = r.policy.required)
    (done : Completion s w req c.input c.budget) (reply : a = expectedReply r c) :
    Agrees s c a := by
  obtain ⟨v,pc,bytes,charge,_⟩ := done.every
  rw [ct] at bytes charge
  subst a
  exact ⟨v,pc,bytes,charge⟩

/-- A concrete publication with the raw and guest bindings, a reader
    protected through the call, and an authentic operator at both checks. -/
theorem delivered {q : Deployment.State α} {last i} {d : Publication α} {t : Approval.Context}
    (path : Restart.History (readBE t.domain.val) (.offline last) q)
    (owns : holds d i q) {r : Binding.Record} {host : Bytes}
    (evidence : Binding.Certified d.frozen.policy.required d.held.record host r)
    (name : d.frozen.name = r.name) (text : d.frozen.text = r.text)
    (parts : d.held.sections = r.sections)
    {allow : Approval.Allowed} {c g} {e : Conditions} {x a}
    (trusted : e.signature = true → e.signatureAgain = true →
      Approval.endorsed allow (Approval.message t d.frozen.policy d.frozen.digests))
    (ok : (run d c g e x).decision = .returned a) :
    g = [] ∧ PresentedExactly d.frozen c ∧ x = .frame (some d.held) (some a) ∧
    e.finalLease = true ∧ e.onTime = true ∧ a = expectedReply d.frozen c ∧
    ∃ p analysis s, Binding.Raw r p analysis ∧ contract s = d.frozen.policy.required ∧
      Security.ModelSecurity s r.sections ∧ allow t d.frozen.policy d.frozen.digests ∧
      shown d.frozen c = d.frozen.original ∧ Agrees s c a ∧
      Completion s r.sections (freshRequest r.sections.inner.data.toList) c.input c.budget := by
  obtain ⟨ready,frame,_,again,lease,answer,time⟩ := (success _ _ _ _ _ _).mp ok
  obtain ⟨ng,gate⟩ := worker_gate (Restart.reader path owns).valid ready
    (fun h => trusted h again) _ rfl
  obtain ⟨p,b,s,raw,ct,sec,calls⟩ := Binding.aligned path owns evidence name text parts
  obtain ⟨allowed,_,_,_,original,done⟩ := calls _ _ _ _ _ gate
  have showOk := (presentation_iff _ _ (name.trans evidence.single)).mp
    ⟨((began _ _ _ _).mp ready.1).1,original⟩
  exact ⟨ng,showOk,frame,lease,time,answer,
    p,b,s,raw,ct,sec,allowed,original,agrees ct done answer,done⟩

/-- A serial history for one owner. A failed lease latches the owner
    offline. Route, reader, grant and capacity errors do not themselves
    read the second lease. Separate installations have separate histories. -/
structure Sample (α : Type) where
  call : Call
  grants : Grants
  env : Conditions
  exchange : Exchange α

def effective (live : Bool) (e : Conditions) :=
  {e with initialLease := live && e.initialLease}

def next (r : Frozen) (live : Bool) (c : Call) (g : Grants) (e : Conditions) : Bool :=
  live && match beginCall r c g (effective live e) with
    | some (.lease,_) => false
    | some _ => true
    | none => e.finalLease

def series (d : Publication α) : Bool → List (Sample α) → List Trace × Bool
  | live, [] => ([],live)
  | live, a :: tail =>
    let later := series d (next d.frozen live a.call a.grants a.env) tail
    (run d a.call a.grants (effective live a.env) a.exchange :: later.1,later.2)

theorem latched (d : Publication α) (samples : List (Sample α)) :
    (series d false samples).2 = false ∧
    ∀ t ∈ (series d false samples).1, ∃ reason, t.decision = .refused reason := by
  induction samples with
  | nil => simp [series]
  | cons a tail ih =>
    simp only [series,show next d.frozen false a.call a.grants a.env = false by rfl]
    refine ⟨ih.1,?_⟩
    intro t mem
    rcases List.mem_cons.mp mem with fst|rest
    · subst t
      simp [run,beginCall,effective]
      split_ifs <;> simp
    · exact ih.2 t rest

theorem initial_loss (d : Publication α) (a : Sample α) (tail : List (Sample α))
    (route : RouteOK a.call) (reader : a.env.reader = true) (lost : a.env.initialLease = false) :
    series d true (a :: tail) =
      (⟨.lease,.refused .assumptions⟩ :: (series d false tail).1,false) := by
  have stop : beginCall d.frozen a.call a.grants (effective true a.env) =
      some (.lease,.assumptions) := by
    simp [beginCall,(route_iff _).mpr route,effective,reader,lost]
  simp [series,run,next,stop,(latched d tail).1]

theorem lease_loss (d : Publication α) (a : Sample α) (tail : List (Sample α))
    (begun : beginCall d.frozen a.call a.grants (effective true a.env) = none)
    (lost : a.env.finalLease = false) :
    (series d true (a :: tail)).2 = false ∧
    ∀ t ∈ (series d true (a :: tail)).1, ∃ reason, t.decision = .refused reason := by
  have off : next d.frozen true a.call a.grants a.env = false := by simp [next,begun,lost]
  have later := latched d tail
  simp only [series,off]
  refine ⟨later.1,?_⟩
  intro t mem
  rcases List.mem_cons.mp mem with fst|rest
  · subst t
    exact ⟨_,final_lease_wins a.exchange begun lost⟩
  · exact later.2 t rest

inductive Together (d : Publication α) : List (Sample α) → List (Sample α) → Prop where
  | nil : Together d [] []
  | cons {c e g h x y left right} : (g = [] ↔ h = []) → Paired d c x y →
      Together d left right → Together d (⟨c,g,e,x⟩ :: left) (⟨c,h,e,y⟩ :: right)

theorem serial_low {d : Publication α} {left right} (pair : Together d left right) (live : Bool) :
    series d live left = series d live right := by
  induction pair generalizing live with
  | nil => rfl
  | @cons c e g h x y left right grants exchange _ ih =>
    have same : beginCall d.frozen c g (effective live e) =
        beginCall d.frozen c h (effective live e) := by
      by_cases hg : g = []
      · rw [hg,grants.mp hg]
      · have hh := mt grants.mpr hg
        simp [beginCall,preflight,hg,hh]
    simp only [series,low _ grants exchange,next,same,ih]

/-- Instantiate the result at concrete, kernel-checked record bytes.
    The observer theorem covers all serial histories, including failures. -/
def AtRecord (contract : Contract) (bytes host : Bytes) (r : Binding.Record) : Prop :=
  Binding.Certified contract bytes host r ∧
  ∀ {β : Type} [DecidableEq β] (d : Publication β),
    d.frozen.policy.required = contract → d.held.record = bytes →
    d.frozen.name = r.name → d.frozen.text = r.text → d.held.sections = r.sections →
    (∀ a tail, RouteOK a.call → a.env.reader = true → a.env.initialLease = false →
      series d true (a :: tail) =
        (⟨.lease,.refused .assumptions⟩ :: (series d false tail).1,false)) ∧
    (∀ c g e, Ready d c g e → ∀ detail,
      run d c g e (.failed detail) =
        ⟨.transport,.refused (if e.finalLease then .rejected else .assumptions)⟩) ∧
    (∀ c xs, Array.size xs = c.input.size → ∀ g e,
      beginCall d.frozen {c with input := xs} g e = beginCall d.frozen c g e) ∧
    (∀ c : Call, d.frozen.Valid → RouteOK c → shown d.frozen c = d.frozen.original →
      c.input.size ≤ d.frozen.policy.limit →
      sufficient contract c.input.size ≤ c.budget → c.budget ≤ d.frozen.policy.ceiling →
      let a := expectedReply d.frozen c
      (run d c [] {} (.frame (some d.held) (some a))).decision = .returned a) ∧
    (∀ left right, Together d left right → ∀ live, series d live left = series d live right) ∧
    (∀ a tail, beginCall d.frozen a.call a.grants (effective true a.env) = none →
      a.env.finalLease = false →
      ∀ t ∈ (series d true (a :: tail)).1, ∃ reason, t.decision = .refused reason) ∧
    ∀ q last i (t : Approval.Context),
      Restart.History (readBE t.domain.val) (.offline last) q → holds d i q →
      ∀ (allow : Approval.Allowed) c g (e : Conditions) x a,
        (e.signature = true → e.signatureAgain = true →
          Approval.endorsed allow (Approval.message t d.frozen.policy d.frozen.digests)) →
        (run d c g e x).decision = .returned a →
        g = [] ∧ PresentedExactly d.frozen c ∧ a = expectedReply d.frozen c ∧ allow t d.frozen.policy d.frozen.digests ∧
        ∃ p analysis s, Binding.Raw r p analysis ∧ Catalogue.contract s = contract ∧
          Security.ModelSecurity s r.sections ∧ Agrees s c a ∧
          Completion s r.sections (freshRequest r.sections.inner.data.toList) c.input c.budget

theorem for_record {ct bytes host r} (proof : Binding.Certified ct bytes host r) :
    AtRecord ct bytes host r := by
  refine ⟨proof,?_⟩
  intro β inst d eq record name text sections
  subst ct bytes
  refine ⟨initial_loss d,fun _ _ _ => worker_failure,equal_length _,
    fun c v rc => funded v c ((route_iff _).mpr rc),
    fun _ _ => serial_low,fun a tail started lost => (lease_loss d a tail started lost).2,?_⟩
  intro q last i t path owns allow c g e x a auth ok
  obtain ⟨ng,route,_,_,_,out,p,analysis,s,raw,contract,sec,allowed,_,agree,done⟩ :=
    delivered path owns proof name text sections auth ok
  exact ⟨ng,route,out,allowed,p,analysis,s,raw,contract,sec,agree,done⟩

end Functional.Wasm.Admission
