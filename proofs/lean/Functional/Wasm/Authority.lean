import Functional.Wasm.Inner

namespace Functional.Wasm.Security
open Spec Spec.Context Spec.Instantiation

/-- Balance and read authority are checked against the initial owned
    region, never against the entire available page. -/
structure Ledger (xs : Array UInt8) (b : Nat) (m : Machine) : Prop where
  balance : m.credit + debits m.events = b
  reads : recorded ⟨xs⟩ m.events
  refused : (readout m).1.refused = true →
    m.credit = 0 ∧ m.events = Pilot.paid xs b

theorem visible_debits (tr : List Event) : debits (Pilot.visible tr) = debits tr := by
  induction tr with
  | nil => rfl
  | cons e _ ih => cases e <;> simp [debits,Pilot.visible,ih]

theorem visible_reads {xs : Functional.Store} {tr : List Event}
    (h : recorded xs tr) : recorded xs (Pilot.visible tr) := by
  induction tr with
  | nil => trivial
  | cons e _ ih =>
    cases e with
    | read => exact ⟨h.1,ih h.2⟩
    | _ => exact ih h

theorem accounted_air (s : Subject) (xs : Array UInt8) (b a : Nat) :
    let r := Schedule.sourceNotice (air s xs b a)
    r.fuel + debits r.events = b ∧ recorded ⟨xs⟩ r.events := by
  have ok := all_prefixes_accounted (source s) xs b a
  change Accounted _ _ (air s xs b a).finalState at ok
  obtain ⟨_,reads,credit⟩ := ok
  have seen := visible_reads reads
  have sum := (congrArg ((air s xs b a).finalState.fuel + ·) (visible_debits _)).trans credit
  cases e : air s xs b a <;> rw [e] at seen sum
  · exact ⟨sum,seen⟩
  · exact ⟨sum,seen⟩
  · rename_i err _
    cases err <;> exact ⟨sum,seen⟩

theorem shorten {s xs b path n i} (p : RunsByRules s xs b path n)
    (hi : i ≤ n) : RunsByRules s xs b path i :=
  ⟨p.1,fun j hj => p.2 j (Nat.lt_of_lt_of_le hj hi)⟩

theorem source_at {s xs b path n} (r : RuleAgreement s xs b)
    (p : RunsByRules s xs b path n) :
    ∃ a, (readout (path n)).1 = Schedule.sourceNotice (air s xs b a) := by
  obtain ⟨_,_,t,_,schedule,_⟩ := r.executions _ _ p
  obtain ⟨k,_,clock,_,stop,_,all,_⟩ := schedule
  have last := all k (Nat.le_refl _)
  rw [stop] at last
  exact ⟨t.a,congrArg Prod.fst last.2⟩

theorem ledger {s xs b path n} (r : RuleAgreement s xs b)
    (refusals : Schedule.ExactRefusal (Schedule.pilotRuns s xs b).a s xs b)
    (p : RunsByRules s xs b path n) : Ledger xs b (path n) := by
  obtain ⟨a,eq⟩ := source_at r p
  have ok := accounted_air s xs b a
  rw [← eq] at ok
  refine ⟨ok.1,ok.2,?_⟩
  intro refused
  rw [eq] at refused
  have endp := refusals.2 a refused a (Nat.le_refl _)
  have h := eq.trans endp
  exact ⟨congrArg Schedule.Notice.fuel h,congrArg Schedule.Notice.events h⟩

theorem extend {s xs b path n} (r : RuleAgreement s xs b)
    (p : RunsByRules s xs b path n) {ls t} (live : (path n).phase = .frame ls t) :
    ∃ longer, RunsByRules s xs b longer (n+1) ∧ longer n = path n := by
  let q := tick (staged (body s) xs) (path n)
  let longer := fun i => if i ≤ n then path i else q
  have d := (r.choices _ _ p q).mpr (.inl ⟨⟨ls,t,live⟩,rfl⟩)
  refine ⟨longer,⟨by simp [longer,p.1],?_⟩,by simp [longer]⟩
  intro i hi
  by_cases e : i = n
  · subst i
    simpa [longer,Nat.not_succ_le_self] using d
  · simpa only [longer,if_pos (show i ≤ n by omega),if_pos (show i+1 ≤ n by omega)]
      using p.2 i (by omega)

theorem every_edge {s xs b path n} (r : RuleAgreement s xs b)
    (refusals : Schedule.ExactRefusal (Schedule.pilotRuns s xs b).a s xs b)
    (p : RunsByRules s xs b path n) {i} (hi : i < n) :
    Boundary (path i) (path (i+1)) :=
  boundary (binding _ _).1 (inner_execution p i (Nat.le_of_lt hi)) (p.2 i hi)
    (fun h => ((ledger r refusals (shorten p (Nat.le_of_lt hi))).refused h).1)

def Permitted (xs : Array UInt8) : Command → Prop
  | .lookup x vs | .invoke x vs => x = 0 ∧ ∃ tail, vs = .i32 1 :: tail
  | .load a => (Functional.Store.mk xs).owns a
  | .internal | .stopped => True
  | .malformed => False

theorem successor {s xs b path n} (r : RuleAgreement s xs b)
    (refusals : Schedule.ExactRefusal (Schedule.pilotRuns s xs b).a s xs b)
    (p : RunsByRules s xs b path n)
    (g : current (path n) ≠ .stopped) (h : current (path n) ≠ .internal) :
    ∃ longer ls u, RunsByRules s xs b longer (n+1) ∧
      (longer (n+1)).phase = .frame ls u ∧
      Effect (current (path n)) (path n).credit (path n).events u
        (longer (n+1)).credit (longer (n+1)).events := by
  have live : ∃ ls t, (path n).phase = .frame ls t := by
    cases e : (path n).phase with
    | frame => exact ⟨_,_,rfl⟩
    | done => exact False.elim (g (by rw [current,e]))
    | invalid => exact False.elim ((r.executions _ _ p).1 n (Nat.le_refl _) e)
  obtain ⟨_,_,live⟩ := live
  obtain ⟨longer,ext,e⟩ := extend r p live
  have edge := every_edge r refusals ext (Nat.lt_succ_self n)
  rw [e,Boundary] at edge
  cases phase : (longer (n+1)).phase <;> rw [phase] at edge
  · exact ⟨_,_,_,ext,phase,edge⟩
  · rename_i result
    cases result <;> first | contradiction | exact False.elim (h edge.1)
  · contradiction

theorem pending {s xs b path n} (r : RuleAgreement s xs b)
    (refusals : Schedule.ExactRefusal (Schedule.pilotRuns s xs b).a s xs b)
    (p : RunsByRules s xs b path n) {x vs} (k : current (path n) = .invoke x vs) :
    x = 0 ∧ ∃ tail, vs = .i32 1 :: tail := by
  obtain ⟨_,_,_,_,_,out⟩ := successor r refusals p (by simp [k]) (by simp [k])
  rw [k] at out
  exact ⟨out.1,out.2.1⟩

/-- Also checks the next attempted load or call at an unfinished prefix.
    The successor used by this proof need not be part of the given path. -/
theorem permitted {s xs b path n} (r : RuleAgreement s xs b)
    (refusals : Schedule.ExactRefusal (Schedule.pilotRuns s xs b).a s xs b)
    (p : RunsByRules s xs b path n) : Permitted xs (current (path n)) := by
  cases e : current (path n) with
  | internal | stopped => trivial
  | invoke => exact pending r refusals p e
  | lookup x vs =>
    obtain ⟨longer,ls,u,ext,phase,out⟩ := successor r refusals p (by simp [e]) (by simp [e])
    rw [e,Effect] at out
    have k : current (longer (n+1)) = .invoke 0 vs := by rw [current,phase]; exact out.2.1
    exact ⟨out.1,(pending r refusals ext k).2⟩
  | load a =>
    obtain ⟨longer,_,_,ext,_,out⟩ := successor r refusals p (by simp [e]) (by simp [e])
    rw [e,Effect] at out
    obtain ⟨v,ev⟩ := out.2
    have reads := (ledger r refusals ext).reads
    rw [ev,recorded] at reads
    exact read_owned reads.1
  | malformed =>
    obtain ⟨_,_,_,_,_,out⟩ := successor r refusals p (by simp [e]) (by simp [e])
    rw [e] at out
    exact out

/-- A delegated operation includes even a pending attempt to reach
    any import or guest function other than the unit meter. -/
def otherTarget : Command → Option Nat
  | .lookup x _ | .invoke x _ => if x = 0 then none else some x
  | .malformed => some 0
  | .internal | .load _ | .stopped => none

def targets (path : Nat → Machine) (n : Nat) :=
  (List.range (n+1)).filterMap fun i => otherTarget (current (path i))

theorem no_others {xs c} (p : Permitted xs c) : otherTarget c = none := by
  cases c with
  | lookup | invoke => simp [otherTarget,p.1]
  | malformed => contradiction
  | _ => rfl

theorem no_attempts {xs path n} (h : ∀ i ≤ n, Permitted xs (current (path i))) :
    targets path n = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x hit
  obtain ⟨i,range,he⟩ := List.mem_filterMap.mp hit
  have le := Nat.le_of_lt_succ (List.mem_range.mp range)
  rw [no_others (h i le)] at he
  contradiction

/-- The returned word addresses only the original input, including
    on the empty result path where the ABI does not dereference it. -/
theorem output_safe {s xs b path n} (hx : xs.size ≤ 4096)
    (r : RuleAgreement s xs b) (p : RunsByRules s xs b path n)
    {v} (ok : (path n).phase = .done (.returned v)) :
    need s xs ≤ b ∧ v = Pilot.packed (outputBytes s xs).size ∧
    (outputBytes s xs).size ≤ xs.size ∧
    v.toNat / 2^32 = base ∧
    v.toNat % 2^32 = (outputBytes s xs).size ∧
    unpackResult xs v = some (outputBytes s xs) := by
  have terminal : Halted (staged (body s) xs) (path n) := by
    rintro ⟨y,q⟩
    generalize path n = m at *
    cases q <;> contradiction
  obtain ⟨_,_,_,_,_,endp⟩ := r.executions path n p
  rw [(endp terminal).2] at ok
  have result : need s xs ≤ b ∧ v = Pilot.packed (outputBytes s xs).size ∧
      (outputBytes s xs).size ≤ xs.size ∧ outputBytes s xs = xs.extract 0 (outputBytes s xs).size := by
    cases s with
    | echo =>
      simp [expected,finalState] at ok
      simp [need,outputBytes,ok]
    | line l =>
      by_cases enough : Pilot.cost xs ≤ b
      · simp [expected,answer,enough,finalState] at ok
        have le : Pilot.resultSize xs ≤ xs.size := Nat.min_le_right _ _
        simp [need,enough,outputBytes,Pilot.firstLine,ok,Nat.min_eq_left le,le]
      · simp [expected,answer,enough,finalState] at ok
  obtain ⟨budget,rfl,size,bytes⟩ := result
  have hv := Pilot.packed_exact (outputBytes s xs).size (by omega)
  refine ⟨budget,rfl,size,?_,?_,?_⟩
  · unfold base at *
    omega
  · unfold base at hv
    omega
  · rw [unpack_exact xs hx _ size,← bytes]

/-- A successful engine prefix determines both the guest and the complete
    meter at the preceding instruction. The engine budget and the host
    cooperative credit remain separate. -/
theorem engine_parent {xs n c m q u} (h : engine xs (n+1) c m = some (q,u)) :
    ∃ prior meter, engine xs n c m = some (prior,meter) ∧
      q = Wasm.step xs prior ∧ u = charge meter prior.pc := by
  induction n generalizing c m with
  | zero =>
    rw [engine] at h
    split at h
    · contradiction
    · rw [engine] at h
      cases h
      exact ⟨c,m,rfl,rfl,rfl⟩
  | succ n ih =>
    rw [engine] at h
    split at h
    · contradiction
    · rename_i allowed
      obtain ⟨p,v,prev,step,meter⟩ := ih h
      exact ⟨p,v,by rw [engine,if_neg allowed,prev],step,meter⟩

def meterAt (s : Subject) (xs : Array UInt8) (b : Nat) : Nat → Meter
  | 0 => ⟨0,1,0⟩
  | i+1 => charge (meterAt s xs b i) (wasm s xs b i).pc

theorem meter_exact (s : Subject) (xs : Array UInt8) (hx : xs.size ≤ 4096) (b i : Nat)
    (bound : i ≤ nWasm xs) :
    Wasm.launch xs (body s) b i = some (wasm s xs b i,meterAt s xs b i) ∧
    (meterAt s xs b i).saved ≤ (meterAt s xs b i).flushed ∧
    (meterAt s xs b i).total ≤ 1+i ∧ 1+i ≤ 196657 ∧ 196657 < limit := by
  induction i with
  | zero => exact ⟨rfl,Nat.zero_le _,Nat.le_refl _,by decide,by decide⟩
  | succ i ih =>
    obtain ⟨prev,old,_⟩ := ih (by omega)
    obtain ⟨m,now,le,bound,cap⟩ := launch_bound s xs hx b (i+1) bound
    have engineRun : engine xs (i+1) (start (body s) xs b) ⟨0,1,0⟩ = _ := now
    obtain ⟨p,v,h,_,eq⟩ := engine_parent engineRun
    change Wasm.launch xs (body s) b i = _ at h
    rw [prev] at h
    cases h
    change m = meterAt s xs b (i+1) at eq
    rw [eq] at now le
    refine ⟨now,?_,le,bound,cap⟩
    rw [meterAt]
    unfold charge
    split
    · exact Nat.le_refl _
    · split
      · simp only [Meter.total]
        omega
      · exact old

def EngineSafe (s : Subject) (xs : Array UInt8) (b : Nat) : Prop :=
  ∀ i ≤ nWasm xs,
    Wasm.launch xs (body s) b i = some (wasm s xs b i,meterAt s xs b i) ∧
    (meterAt s xs b i).saved ≤ (meterAt s xs b i).flushed ∧
    (meterAt s xs b i).total ≤ 1+i ∧ 1+i ≤ 196657 ∧ 196657 < limit ∧
    (i < nWasm xs →
      let pc := (wasm s xs b i).pc
      let m := meterAt s xs b (i+1)
      m.total = (meterAt s xs b i).total + costOf pc ∧
      (save pc = true → m.saved = m.total) ∧
      (flush pc = true → m.pending = 0))

theorem engine_safe (s : Subject) (xs : Array UInt8) (hx : xs.size ≤ 4096) (b : Nat) :
    EngineSafe s xs b := by
  intro i hi
  obtain ⟨a,b1,c,d,e⟩ := meter_exact s xs hx b i hi
  refine ⟨a,b1,c,d,e,fun _ => ⟨(charged _ _).1,saved _ _,?_⟩⟩
  intro flushes
  dsimp only [meterAt,charge]
  split <;> rfl

open Catalogue

def Accepts (s : Subject) (w : Sections) (req : Wasm.Request) :=
  check s w.a0 w.a1 w.a2 w.selection w.inner w.outer = true ∧
  select req w.inner = some (body s)

/-- No capability, authority slot or release channel is installed by
    this launch. The one table slot contains an inner function reference. -/
structure Isolated (s : Subject) (w : Sections) (req : Wasm.Request) (xs : Array UInt8) : Prop where
  exactImage : req.supplied = w.inner.data.toList ∧ req.normalized = w.inner.data.toList ∧
    req.host = profile ∧ ∀ hit, req.hit = some hit →
      hit.image = w.inner.data.toList ∧ hit.fn = body s
  ring : req.exportName = "tool__tool_main" ∧ req.functionIndex = 8 ∧
    req.outerRing = false ∧ w.outer.size = 0 ∧ w.selection.data.toList = entry
  grants : req.grantCount = 0
  declarations : ∀ d fn, Spec.Module d fn w.inner.data.toList →
    link d = some interfaceV1 ∧ closedCode fn.code = true ∧ fn = body s
  ownerBound : (staged (body s) xs).funcs[8]? =
    some ⟨Linking.roll entryType,.guest owner 8 (body s)⟩ ∧
    (staged (body s) xs).tables = [⟨1,[some 8]⟩]
  meter : linkedFuel (staged (body s) xs) ∧ owner.funcs[0]? = some 0 ∧
    Linking.expand fuelType = some ⟨[.i32],[]⟩

theorem isolated {s w req xs b} (h : Accepts s w req)
    (proof : Corresponds s w.a0 w.a1 w.a2 w.selection w.inner w.outer xs b) :
    Isolated s w req xs := by
  obtain ⟨image,norm,host,name,idx,ring,grants,_,hit⟩ := Wasm.selected h.2
  refine ⟨⟨image,norm,host,hit⟩,⟨name,idx,ring,proof.selected.2,proof.selected.1⟩,grants,?_,
    ⟨(lookup_ready _).1,rfl⟩,binding _ _⟩
  intro d fn parsed
  obtain ⟨_,agree,names⟩ := proof.moduleType _ _ parsed
  rw [agree.imports] at names
  have eq := (proof.unique _ _ parsed).2
  exact ⟨names,eq.symm ▸ closed_subject s,eq⟩

structure SafePath (s : Subject) (xs : Array UInt8) (b : Nat)
    (path : Nat → Machine) (n : Nat) : Prop where
  closed : ∀ i ≤ n, IsInner (path i)
  next : ∀ i ≤ n, Permitted xs (current (path i))
  accounts : ∀ i ≤ n, Ledger xs b (path i)
  edges : ∀ i < n, Boundary (path i) (path (i+1))
  noDelegation : targets path n = []
  returned : ∀ i ≤ n, ∀ v, (path i).phase = .done (.returned v) →
    need s xs ≤ b ∧ v = Pilot.packed (outputBytes s xs).size ∧
    (outputBytes s xs).size ≤ xs.size ∧ v.toNat / 2^32 = base ∧
    v.toNat % 2^32 = (outputBytes s xs).size ∧
    unpackResult xs v = some (outputBytes s xs)

theorem safe_path {s xs b path n} (hx : xs.size ≤ 4096)
    (r : RuleAgreement s xs b) (refusals : Schedule.ExactRefusal (Schedule.pilotRuns s xs b).a s xs b)
    (p : RunsByRules s xs b path n) : SafePath s xs b path n := by
  have h (i) (hi : i ≤ n) := permitted r refusals (shorten p hi)
  exact ⟨inner_execution p,h,fun _ hi => ledger r refusals (shorten p hi),
    fun _ hi => every_edge r refusals p hi,no_attempts h,
    fun _ hi _ => output_safe hx r (shorten p hi)⟩

structure Authority (s : Subject) (w : Sections) (req : Wasm.Request)
    (xs : Array UInt8) (b : Nat) : Prop where
  model : Corresponds s w.a0 w.a1 w.a2 w.selection w.inner w.outer xs b
  launch : Isolated s w req xs
  engine : EngineSafe s xs b
  every : ∀ path n, RunsByRules s xs b path n → SafePath s xs b path n

theorem authority {s w req} (h : Accepts s w req) (xs : Array UInt8) (hx : xs.size ≤ 4096)
    (b : Nat) (hb : b < 2^64) : Authority s w req xs b := by
  have p := checked_semantics h.1 xs hx b hb
  exact ⟨p,isolated h p,engine_safe s xs hx b,fun _ _ => safe_path hx p.rules p.refusals.1⟩

theorem actual_invocation {s w req} (h : Accepts s w req) (xs : Array UInt8)
    (hx : xs.size ≤ 4096) (b : Nat) (hb : b < 2^64) :
    invoke s w.a0 w.a1 w.a2 w.selection w.inner w.outer req xs b =
       some (expected s xs b,meterAt s xs b (nWasm xs)) := by
  have hi := Wasm.initialized (body s) xs hx b hb
  have eq := ((authority h xs hx b hb).engine _ (Nat.le_refl _)).1
  rw [wasm_result s xs hx b _ (Nat.le_refl _)] at eq
  simpa [invoke,guard,h.1,h.2,hi,Wasm.launch,limit] using eq

theorem checked_invocation {s : Subject} {w : Sections} {req xs b o meter}
    (h : invoke s w.a0 w.a1 w.a2 w.selection w.inner w.outer req xs b = some (o,meter)) :
    Authority s w req xs b ∧ o = expected s xs b ∧ meter = meterAt s xs b (nWasm xs) := by
  obtain ⟨c,sel,hx,hb,_⟩ := invoked h
  have a : Accepts s w req := ⟨c,sel⟩
  have eq := Option.some.inj (h.symm.trans (actual_invocation a xs hx b hb))
  exact ⟨authority a xs hx b hb,congrArg Prod.fst eq,congrArg Prod.snd eq⟩

theorem no_bad_result {s xs b path n w req}
    (a : Authority s w req xs b) (p : RunsByRules s xs b path n) :
    (path n).phase ≠ .done .trap ∧ ∀ j, (path n).phase ≠ .done (.forbidden j) := by
  cases n with
  | zero =>
    rw [p.1]
    exact ⟨by intro h; contradiction,by intros j h; contradiction⟩
  | succ n =>
    have bd := (a.every path (n+1) p).edges n (Nat.lt_succ_self _)
    unfold Boundary at bd
    constructor
    · intro h; rw [h] at bd; contradiction
    · intro j h; rw [h] at bd; contradiction

end Functional.Wasm.Security
