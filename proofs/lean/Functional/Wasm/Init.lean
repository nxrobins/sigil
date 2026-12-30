import Functional.Wasm.Closure

namespace Functional.Wasm.Spec

/-- Logical addresses of a fresh store with just the eight host functions.
    Only module-visible cells are retained. The temporary globals used by
    evalglobals are not reachable through the allocated module. -/
abbrev Host := List (String × String × List Kind × List Kind)

def hosts : Host := imports.map fun (field,t) => ("sigil",field,t.args,t.results)

def link (d : Shape) : Option Host := d.imports.mapM fun (mod,field,i) => do
  let sig ← d.types[i]?
  return (mod,field,sig.args,sig.results)

def resolve (exports : List Export) (field : String) : Option External :=
  (exports.find? fun (nm,_) => nm == field).map Prod.snd

namespace Linking

/-- Pair the names from the module with its closed import types. A
    missing or surplus type, nonfunction or invalid selector fails. -/
def typedHost : List Import → List Extern → Option Host
  | [], [] => some []
  | (m,f,_)::is, .func dt::ts => do
    let t ← expand dt
    let rest ← typedHost is ts
    return (m,f,t.args,t.results) :: rest
  | _, _ => none

theorem host_agrees {types is ds} (p : Imported types is ds) :
    typedHost is (ds.map Extern.func) = is.mapM fun (m,f,i) => do
      let t ← types[i]?
      return (m,f,t.args,t.results) := by
  induction p with
  | nil => rfl
  | @cons m f i is ds t dt hit ok _ ih =>
    rw [List.getElem?_map] at hit
    cases eq : types[i]? with
    | none => simp [eq] at hit
    | some a =>
      simp [eq] at hit
      subst dt
      simp [typedHost,close_eq,expand_roll,eq,ih,List.mapM_cons]

def externalAt (d : Shape) : External → Option Extern
  | .func x => (functionAt d x).map (Extern.func ∘ roll)
  | .mem x => if x = 0 then some (.mem d.pages) else none
  | .global x => if x = 0 then some .global else none

def exportType (ts : List (String × Extern)) (field : String) : Option Extern :=
  (ts.find? fun (nm,_) => nm == field).map Prod.snd

theorem lookup_agrees {d ds index ty} (p : Bound d ds)
    (h : Lookup (contextAt d ds .exported) index ty) :
    externalAt d index = some ty := by
  rw [phases] at h
  cases h with
  | @func i dt hit =>
    change ((functions ds).map Cell.function)[i]? = _ at hit
    rw [List.getElem?_map,all_functions p] at hit
    cases eq : functionAt d i with
    | none => simp [eq] at hit
    | some t =>
      simp [eq] at hit
      subst dt
      simp [externalAt,eq]
  | @mem i n hit =>
    change ([Cell.memory32 d.pages] : List Cell)[i]? = _ at hit
    cases i <;> simp_all [externalAt]
  | @global i hit =>
    change ([Cell.global32] : List Cell)[i]? = _ at hit
    cases i <;> simp_all [externalAt]

theorem export_agrees {d ds es ts} (p : Bound d ds)
    (h : Exported (contextAt d ds .exported) es ts) (field : String) :
    (resolve es field).bind (externalAt d) = exportType ts field := by
  induction h with
  | nil => rfl
  | @cons name i t es ts hit _ ih =>
    by_cases eq : name = field
    · simpa [resolve,exportType,eq] using lookup_agrees p hit
    · simpa [resolve,exportType,eq] using ih

structure Agrees (d : Shape) (m : Interface) : Prop where
  imports : typedHost d.imports m.inputs = link d
  exports : ∀ field, (resolve d.exports field).bind (externalAt d) = exportType m.outputs field

theorem interface_agrees {d b m} (p : Judged d b m) : Agrees d m := by
  obtain ⟨ds,ts,h,rfl⟩ := p
  unfold externalTypes
  rw [closure_eq]
  exact ⟨host_agrees h.bindings.imported,export_agrees h.bindings h.exports⟩

end Linking

structure Allocation where
  addresses : List Nat
  bump : Nat
  bytes : Nat
  slots : List (Option Nat)
  segment : List Nat

/-- Singular table, memory and mutable global. Constant expressions are
    i32.const, ref.null and ref.func. Function type indices are closed. -/
def allocate (d : Shape) (host : Host) : Option Allocation := do
  guard (link d = some host)
  let addrs := List.range host.length ++ [host.length]
  let refs ← d.functions.mapM fun i => addrs[i]?
  return ⟨addrs,d.initial,d.pages * 65536,List.replicate d.minimum none,refs⟩

/-- TABLE.INIT's bounds checks, zero case and repeated TABLE.SET.
    Only the one active element segment exists. -/
def tableInit (refs : List Nat) (toPos fromPos : Nat) (table : List (Option Nat)) :
    Nat → Option (List (Option Nat))
  | 0 => do
    guard (toPos ≤ table.length ∧ fromPos ≤ refs.length)
    return table
  | n+1 => do
    guard (toPos + (n+1) ≤ table.length ∧ fromPos + (n+1) ≤ refs.length)
    let r ← refs[fromPos]?
    tableInit refs (toPos+1) (fromPos+1) (table.set toPos (some r)) n

def activate (d : Shape) (a : Allocation) : Option Allocation := do
  guard (d.table = 0)
  let slots ← tableInit a.segment d.offset 0 a.slots a.segment.length
  return {a with slots, segment := []}

theorem allocated : allocate pilot hosts =
    some ⟨[0,1,2,3,4,5,6,7,8],1024,65536,[none],[8]⟩ := by rfl

theorem activated :
    (allocate pilot hosts >>= activate pilot) =
    some ⟨[0,1,2,3,4,5,6,7,8],1024,65536,[some 8],[]⟩ := by rfl

def defaultValue : Kind → Value
  | .i32 => .i32 (BitVec.ofNat 32 Validation.defaultInt)
  | .i64 => .i64 (BitVec.ofNat 64 Validation.defaultInt)

theorem defaults : defaultValue = zero := by
  funext t
  cases t <;> rfl

/-- The embedding writes xs at the initial BUMP_PTR, advances that cell,
    and invokes the selected function by address. All other cells in the
    freshly allocated memory retain their initial zero. -/
structure Entered where
  store : Allocation
  memory : Memory
  state : Redex

def enter (d : Shape) (host : Host) (fn : Body) (field : String)
    (xs : Array UInt8) (b : Nat) : Option Entered := do
  let a ← allocate d host >>= activate d
  let some (.mem 0) := resolve d.exports "memory" | none
  let some (.global 0) := resolve d.exports "BUMP_PTR" | none
  let some (.func x) := resolve d.exports field | none
  let addr ← a.addresses[x]?
  guard (addr = host.length)
  guard (xs.size ≤ 4096 ∧ b < 2^64 ∧ a.bump + xs.size ≤ a.bytes)
  let memory := fun i =>
    if i < a.bytes then
      if a.bump ≤ i ∧ i < a.bump + xs.size then xs[i-a.bump]? else some 0
    else none
  let args := [Value.i64 (BitVec.ofNat 64 a.bump),.i64 (BitVec.ofNat 64 xs.size)]
  let frame := args ++ fn.locals.map defaultValue
  return ⟨{a with bump := a.bump + xs.size},memory,⟨.region fn.code [] frame [],b,[]⟩⟩

theorem entered (fn : Body) (xs : Array UInt8) (hx : xs.size ≤ 4096) (b : Nat) (hb : b < 2^64) :
    enter pilot hosts fn "tool__tool_main" xs b =
      some ⟨⟨[0,1,2,3,4,5,6,7,8],base+xs.size,65536,[some 8],[]⟩,
        placed xs,embed (start fn xs b)⟩ := by
  have hm : resolve pilot.exports "memory" = some (.mem 0) := rfl
  have hg : resolve pilot.exports "BUMP_PTR" = some (.global 0) := rfl
  have hf : resolve pilot.exports "tool__tool_main" = some (.func 8) := rfl
  have hn : hosts.length = 8 := rfl
  simp [enter,activated,hm,hg,hf,hn,guard,defaults,hx,hb,show 1024+xs.size ≤ 65536 by omega]
  exact ⟨rfl,rfl,rfl⟩

namespace Instantiation

/-- The simplified TABLE.INIT used by the embedding agrees for all offsets
    and counts, including nonempty nested copies and invalid bounds. -/
theorem transfer_ok (refs : List Nat) (i j : Nat) (slots : List (Option Nat)) (n : Nat) :
    transfer refs i j slots n = tableInit refs i j slots n := by
  induction n generalizing i j slots with
  | zero =>
    simp [transfer,tableInit,exceeds,guard]
    repeat' split
    all_goals first | rfl | omega
  | succ n ih =>
    by_cases h : i + (n+1) ≤ slots.length ∧ j + (n+1) ≤ refs.length
    · have h' : ¬ (i+(n+1) > slots.length ∨ j+(n+1) > refs.length) := by omega
      simp [transfer,tableInit,exceeds,guard,h,h',show i < slots.length by omega,
        advanceTable,advanceElem,ih]
    · have h' : i+(n+1) > slots.length ∨ j+(n+1) > refs.length := by omega
      simp [transfer,tableInit,exceeds,guard,h,h']
      rfl

def project (m : Instance) (s : Store) : Option Allocation := do
  let bump ← s.globals[← m.globals[0]?]?
  let mem ← s.mems[← m.mems[0]?]?
  let table ← s.tables[← m.tables[0]?]?
  let refs ← s.elems[← m.elems[0]?]?
  return ⟨m.funcs,bump,mem.bytes,table.slots,refs⟩

theorem allocated_projection (fn : Body) :
    (allocateStore boot linked pilot fn >>= fun (s,m) => project m s) = allocate pilot hosts := by
  rw [installed_ok,allocated]
  rfl

theorem activated_projection (fn : Body) :
    (instantiate pilot fn >>= fun (s,m) => project m s) = (allocate pilot hosts >>= activate pilot) := by
  rw [initialized,activated]
  rfl

def launch (d : Shape) (fn : Body) (name : String) (xs : Array UInt8) (b : Nat) :
    Option (Store × Frame) := do
  let (s,m) ← instantiate d fn
  let some (.mem ma) := resolve m.exports "memory" | none
  let some (.global ga) := resolve m.exports "BUMP_PTR" | none
  let some (.func a) := resolve m.exports name | none
  guard (b < 2^64)
  let (s',args) ← stage s ma ga xs
  let frame ← callGuest s' a args b
  return (s',frame)

theorem launch_ok (fn : Body) (xs : Array UInt8) (hx : xs.size ≤ 4096)
    (b : Nat) (hb : b < 2^64) :
    launch pilot fn "tool__tool_main" xs b =
      some (staged fn xs,⟨owner,1,1,embed (start fn xs b)⟩) := by
  have hm : resolve owner.exports "memory" = some (.mem 0) := rfl
  have hg : resolve owner.exports "BUMP_PTR" = some (.global 1) := rfl
  have hf : resolve owner.exports "tool__tool_main" = some (.func 8) := rfl
  simp [launch,initialized,hm,hg,hf,guard,hb,stage_ok fn xs hx,staged_entry]

def visible (s : Store) (frame : Frame) : Option Entered := do
  let m := frame.context
  let a ← project m s
  let mem ← s.mems[← m.mems[0]?]?
  return ⟨a,mem.read,frame.state⟩

theorem launch_projection (fn : Body) (xs : Array UInt8) (hx : xs.size ≤ 4096)
    (b : Nat) (hb : b < 2^64) :
    (launch pilot fn "tool__tool_main" xs b >>= fun (s,f) => visible s f) =
      enter pilot hosts fn "tool__tool_main" xs b := by
  rw [launch_ok fn xs hx b hb,entered fn xs hx b hb]
  rfl

/-- The checked rules and their projections. The general equations
    distinguish selectors and address vectors that agree on this module. -/
structure Faithful : Prop where
  exports : ∀ m i,
    remap m (.func i) = m.funcs[i]?.map External.func ∧
    remap m (.mem i) = m.mems[i]?.map External.mem ∧
    remap m (.global i) = m.globals[i]?.map External.global
  copying : ∀ refs i j slots n, transfer refs i j slots n = tableInit refs i j slots n
  allocation : ∀ fn,
    (allocateStore boot linked pilot fn >>= fun (s,m) => project m s) = allocate pilot hosts
  activation : ∀ fn,
    (instantiate pilot fn >>= fun (s,m) => project m s) = (allocate pilot hosts >>= activate pilot)

theorem faithful : Faithful :=
  ⟨remapped,transfer_ok,allocated_projection,activated_projection⟩

/-- The initial store supplies every imported type. Only the final global
    is addressable by the guest. The frame is owned by the allocated module,
    with the specified arities and the very same code and memory used in
    the execution theorem. No store or grants are inherited from a cache. -/
structure Realizes (d : Shape) (fn : Body) (xs : Array UInt8) (b : Nat) : Prop where
  rules : Faithful
  typed : Linking.Judged d fn Linking.interface
  provided : supplied boot linked = some Linking.interface.inputs
  allocated : allocateStore boot linked d fn = some (installed fn,owner)
  active : instantiate d fn = some (ready fn,owner)
  imports : supplied (ready fn) linked = some Linking.interface.inputs
  launched : launch d fn "tool__tool_main" xs b =
    some (staged fn xs,⟨owner,1,1,embed (start fn xs b)⟩)
  global : owner.globals = [1] ∧ (staged fn xs).globals = [1024,base+xs.size]
  input : ∀ i (hi : i < xs.size), placed xs (base+i) = some xs[i]
  preserved : ∀ i, i < base ∨ base+xs.size ≤ i → placed xs i = (fresh 1).read i
  agrees : (launch d fn "tool__tool_main" xs b >>= fun (s,f) => visible s f) =
    enter d hosts fn "tool__tool_main" xs b

theorem checked_instance {s : Subject} {a0 a1 a2 selection inner outer : ByteArray}
    (h : check s a0 a1 a2 selection inner outer = true)
    {d fn} (p : Module d fn inner.data.toList)
    (xs : Array UInt8) (hx : xs.size ≤ 4096) (b : Nat) (hb : b < 2^64) :
    Realizes d fn xs b := by
  have typ := (Linking.checked_module h p Linking.interface).mpr rfl
  have heq := (module_unique p (checked_derivation h).1).1
  subst d
  exact ⟨faithful,typ,externaddr_ok,installed_ok fn,initialized fn,(lookup_ready fn).2,
    launch_ok fn xs hx b hb,⟨rfl,rfl⟩,input_written xs hx,outside xs,
    launch_projection fn xs hx b hb⟩

end Instantiation

namespace Context

/-- The nested machine starts from the very store and frame delivered
    by the embedding. Only the selected single-result call is admitted. -/
def fromFrame (fr : Instantiation.Frame) : Option Machine :=
  match fr.frameArity, fr.labelArity, fr.state with
  | 1, 1, ⟨.region c [] ls [],b,es⟩ =>
    some ⟨.frame ls (.label outer (pack [] c)),b,es⟩
  | _, _, _ => none

def enterNested (d : Shape) (fn : Body) (xs : Array UInt8) (b : Nat) :
    Option (World × Machine) := do
  let (world,fr) ← Instantiation.launch d fn "tool__tool_main" xs b
  return (world,← fromFrame fr)

theorem entry {s : Subject} {a0 a1 a2 selection inner outer : ByteArray}
    (h : check s a0 a1 a2 selection inner outer = true)
    {d fn} (p : Module d fn inner.data.toList)
    (xs : Array UInt8) (hx : xs.size ≤ 4096) (b : Nat) (hb : b < 2^64) :
    enterNested d fn xs b =
      some (Instantiation.staged (body s) xs,startAt (body s) xs b) := by
  have store := Instantiation.checked_instance h p xs hx b hb
  unfold enterNested
  rw [store.launched,(module_unique p (checked_derivation h).1).2]
  rfl

end Context

/-- A claim about six checked sections, for the three supported subjects.
    Every prefix can be compared even before a refused debit. The result
    is conditional on the fixed embedding and focused rule definitions. -/
structure Corresponds (s : Subject) (a0 a1 a2 selection inner outer : ByteArray)
    (xs : Array UInt8) (b : Nat) : Prop where
  original : decode a0 = some (source s)
  identical : a1 = a0
  metering : a2.data.toList = Lowering.imageBytes (Lowering.lower (source s))
  binary : Module pilot (body s) inner.data.toList
  unique : ∀ d f, Module d f inner.data.toList → d = pilot ∧ f = body s
  typing : ModuleOK pilot (body s)
  validation : ∀ d f, Module d f inner.data.toList → Validation.Validated d f
  moduleType : ∀ d f, Module d f inner.data.toList →
    (∀ m, Linking.Judged d f m ↔ m = Linking.interface) ∧
    Linking.Agrees d Linking.interface ∧ Linking.typedHost d.imports Linking.interface.inputs = some hosts
  store : ∀ d f, Module d f inner.data.toList → Instantiation.Realizes d f xs b
  rules : Context.RuleAgreement s xs b
  schedules : Context.Schedules s xs b
  nested : Context.AllChoices s xs b ∧ ∀ d f, Module d f inner.data.toList →
    Context.enterNested d f xs b =
      some (Instantiation.staged (body s) xs,Context.startAt (body s) xs b)
  parser : readModule inner.data.toList = some (body s)
  selected : selection.data.toList = entry ∧ outer.size = 0
  invocation : ∃ m, m.total ≤ 196657 ∧
    let cold := freshRequest inner.data.toList
    let warm := {cold with hit := some ⟨inner.data.toList,body s⟩}
    let call := invoke s a0 a1 a2 selection inner outer
    call cold xs b = some (expected s xs b,m) ∧ call warm xs b = some (expected s xs b,m)
  executed : ∃ e, enter pilot hosts (body s) "tool__tool_main" xs b = some e ∧
    e.store.slots = [some 8] ∧ e.store.segment = [] ∧ e.store.bump = base + xs.size ∧
    e.memory = page xs ∧
    (∀ n, many e.memory n e.state = execute s xs b n) ∧
    ∀ n ≥ 7*nWasm xs, many e.memory n e.state = embed (expected s xs b)
  schedule : Schedule.Covered (Schedule.pilotRuns s xs b) (Schedule.limits xs) ∧
    (Schedule.limits xs).sum ≤ 1819068
  refusals : Schedule.Refusals (Schedule.pilotRuns s xs b) s xs b
  requests : Schedule.Requests s xs b
  response : ∀ n, Schedule.Responds (execute s xs b n) (execute s xs b (n+1))
  bound : 7*nWasm xs ≤ 1376592
  stacks : ∀ n, space (execute s xs b n).focus
  output : fulfilled s xs b (expected s xs b)
  outcome : observe (air s xs b (nAir xs)) = some (expected s xs b)
  observations : ∀ v,
    ((∃ n, stateSnap (air s xs b n).finalState = v) ↔
      (∃ n, sample (execute s xs b n) = v)) ∧
    ((∃ n, viewSnap (metered s xs b n) = v) ↔
      (∃ n, sample (execute s xs b n) = v))
  loads : ∀ n, recorded ⟨xs⟩ (execute s xs b n).events
  defined : ∀ n, (execute s xs b n).focus ≠ .unsupported
  imports : ∀ n addr k lbl ls vs, (execute s xs b n).focus = .invokeHost addr k lbl ls vs →
    addr = 0 ∧ ∃ t, vs = .i32 1 :: t

theorem checked_semantics {s : Subject} {a0 a1 a2 selection inner outer : ByteArray}
    (h : check s a0 a1 a2 selection inner outer = true)
    (xs : Array UInt8) (hx : xs.size ≤ 4096) (b : Nat) (hb : b < 2^64) :
    Corresponds s a0 a1 a2 selection inner outer xs b := by
  obtain ⟨hd,h1,_,h2⟩ := Lowering.validated (checked h).1
  obtain ⟨hm,ht,hp,_,_,he,ho⟩ := checked_derivation h
  obtain ⟨m,hc,hw⟩ := invocation_exists h xs hx b hb
  obtain ⟨_,_,_,_,_,hf,_,hu,ha⟩ := invoked hc
  refine ⟨hd,h1,h2,hm,fun _ _ other => module_unique other hm,ht,
    fun _ _ p => Validation.all_derivations h p,?_,
    fun _ _ p => Instantiation.checked_instance h p xs hx b hb,
    Context.rule_agreement s xs hx b,Context.schedules s xs hx b,
    ⟨Context.all_choices s xs hx b,fun _ _ p => Context.entry h p xs hx b hb⟩,hp,⟨he,ho⟩,⟨m,hu,hc,hw⟩,?_,
    Schedule.coherent s xs hx b,Schedule.refusals s xs hx b,Schedule.requests s xs hx b,
    Schedule.pending s xs hx b,
    by unfold nWasm; omega,space_bound s xs b,hf,ha,?_,?_,
    supported s xs hx b, fun n _ _ _ _ _ => host_only s xs hx b n⟩
  · intro d f p
    have typ := Linking.checked_module h p
    have agreement := Linking.interface_agrees ((typ Linking.interface).mpr rfl)
    refine ⟨typ,agreement,?_⟩
    rw [agreement.imports,(module_unique p hm).1]
    rfl
  · exact ⟨_,entered (body s) xs hx b hb,rfl,rfl,rfl,placed_page xs,
      fun _ => rfl,finishes s xs hx b⟩
  · intro v
    have eq := both_ways s xs hx b v
    have hs := validated_prefixes h xs hx b v
    exact ⟨hs.1.trans eq,hs.2.trans eq⟩
  · intro n
    obtain ⟨j,hj⟩ := (both_ways s xs hx b (sample (execute s xs b n))).mpr ⟨n,rfl⟩
    have eq : (wasm s xs b j).trace = (execute s xs b n).events := congrArg Prod.fst hj
    rw [← eq]
    exact authorized_reads h xs hx b j

end Functional.Wasm.Spec
