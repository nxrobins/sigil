import Functional.Wasm.Simulation

namespace Functional.Wasm.Schedule

open Pilot

/-- A refused debit is visible even though it consumes no fuel. In the
    focused machine its occurrence is the host's refusal, before unwinding.
    A request still awaiting that response has no completed debit. -/
structure Notice where
  events : List Event
  fuel : Nat
  refused : Bool
deriving DecidableEq, Repr

def beginAt (b : Nat) : Notice := ⟨[],b,false⟩

/-- The unique previous distinct observation. Visible events are newest
    first. Restore a spent unit only for an actual payment. -/
def prior : Notice → Notice
  | ⟨es,f,true⟩ => ⟨es,f,false⟩
  | ⟨[],f,false⟩ => beginAt f
  | ⟨.debit :: es,f,false⟩ => ⟨es,f+1,false⟩
  | ⟨_ :: es,f,false⟩ => ⟨es,f,false⟩

def Moves (p q : Notice) : Prop := p = q ∨ p = prior q
abbrev History := Nat → Notice
def Steps (a : History) (b : Nat) : Prop :=
  a 0 = beginAt b ∧ ∀ i, Moves (a i) (a (i+1))

def state (s : State) : Notice := ⟨visible s.trace,s.fuel,false⟩

def sourceNotice : Transition → Notice
  | .failed .exhausted s => ⟨visible s.trace,s.fuel,true⟩
  | t => state t.finalState

def meterNotice : Lowering.View → Notice
  | .aligned t => sourceNotice t
  | .pending s .. => state s

def wasmNotice (c : Config) : Notice :=
  ⟨c.trace,c.fuel,match c.pc with | .halt .exhausted => true | _ => false⟩

def focused (r : Spec.Redex) : Notice :=
  ⟨r.events,r.credit,match r.focus with
    | .escape none _ | .finished .exhausted => true
    | _ => false⟩

theorem source_move (s : State) (op : Op) :
    Moves (state s) (sourceNotice (exec s op)) := by
  cases op <;> simp only [exec,State.binary,State.put,State.choose,State.transfer]
  all_goals repeat' split
  all_goals simp [Moves,state,sourceNotice,Transition.finalState,visible,prior] <;> assumption

theorem source_history (s : Subject) (xs : Array UInt8) (b : Nat) :
    Steps (fun n => sourceNotice (air s xs b n)) b := by
  refine ⟨rfl,fun n => ?_⟩
  simp only [air,sequence]
  cases run (source s) n (initial (source s) xs b) with
  | next t =>
    simp only [resume,run,Functional.step]
    cases fetch (source s) t.frame with
    | none => exact .inl rfl
    | some op =>
      simp only
      have h := source_move t op
      cases he : exec t op <;> rw [he] at h <;> exact h
  | _ => exact .inl rfl

theorem meter_move (q : Lowering.Image) (v : Lowering.View) :
    Moves (meterNotice v) (meterNotice (Lowering.tick q v)) := by
  unfold Lowering.tick
  split
  · split
    · exact .inl rfl
    · exact source_move _ _
    · split
      · exact .inr rfl
      · rename_i f h
        simp [Moves,meterNotice,sourceNotice,Transition.finalState,state,Lowering.charged,
          visible,prior,h]
  · simp only [State.choose,State.transfer]
    split <;> exact .inl rfl
  · exact .inl rfl

theorem meter_history (s : Subject) (xs : Array UInt8) (b : Nat) :
    Steps (fun n => meterNotice (metered s xs b n)) b := by
  refine ⟨rfl,fun n => ?_⟩
  simp only [metered]
  rw [Lowering.compose]
  exact meter_move _ _

set_option maxHeartbeats 1000000 in
theorem instruction_move (xs : Array UInt8) (i : Inst) (k : Code) (lbl : List Label)
    (ls vs : Stack) (f : Nat) (tr : List Event) :
    Moves ⟨tr,f,false⟩ (wasmNotice (instructionStep xs i k lbl ls vs f tr)) := by
  cases i <;> simp only [instructionStep]
  all_goals try simp only [jump]
  all_goals repeat' split
  all_goals simp [Moves,wasmNotice,prior] <;> assumption

theorem wasm_move (xs : Array UInt8) (c : Config) :
    Moves (wasmNotice c) (wasmNotice (step xs c)) := by
  rcases c with ⟨pc,f,tr⟩
  cases pc with
  | halt => exact .inl rfl
  | live code lbl ls vs =>
    cases code with
    | op => exact instruction_move _ _ _ _ _ _ _ _
    | _ =>
      simp only [step]
      all_goals repeat' split
      all_goals first | exact .inl rfl | exact instruction_move _ _ _ _ _ _ _ _

theorem wasm_history (s : Subject) (xs : Array UInt8) (b : Nat) :
    Steps (fun n => wasmNotice (wasm s xs b n)) b := by
  refine ⟨rfl,fun n => ?_⟩
  simp only [wasm]
  rw [compose]
  exact wasm_move _ _

open Spec

set_option maxHeartbeats 1000000 in
theorem operation_move (mem : Memory) (i : Inst) (k : Code) (lbl : List Label)
    (ls vs : Stack) (f : Nat) (tr : List Event) :
    Moves ⟨tr,f,false⟩ (focused (operation mem i k lbl ls vs f tr)) := by
  cases i <;> simp only [operation]
  all_goals repeat' split
  all_goals first | exact .inl rfl | exact .inr rfl

theorem focused_move (mem : Memory) (r : Redex) :
    Moves (focused r) (focused (reduce mem r)) := by
  rcases r with ⟨pc,f,tr⟩
  cases pc with
  | region code lbl ls vs =>
    cases code with
    | op => exact operation_move _ _ _ _ _ _ _ _
    | _ =>
      simp only [reduce]
      all_goals repeat' split
      all_goals first | exact .inl rfl | exact operation_move _ _ _ _ _ _ _ _
  | invokeHost =>
    simp only [reduce]
    repeat' split
    all_goals simp [Moves,focused,prior] <;> assumption
  | escape v n =>
    cases n <;> cases v <;> first | exact .inl rfl | exact .inr rfl
  | _ => exact .inl rfl

theorem focused_history (s : Subject) (xs : Array UInt8) (b : Nat) :
    Steps (fun n => focused (execute s xs b n)) b := by
  refine ⟨rfl,fun n => ?_⟩
  simp only [execute]
  rw [many_add]
  exact focused_move _ _


structure Clocks where
  a : Nat
  m : Nat
  w : Nat
  f : Nat
deriving DecidableEq, Repr

def zeroTime : Clocks := ⟨0,0,0,0⟩
def Clocks.sum (t : Clocks) := t.a + t.m + t.w + t.f

structure Runs where
  a : History
  m : History
  w : History
  f : History

def Consistent (r : Runs) (b : Nat) : Prop :=
  Steps r.a b ∧ Steps r.m b ∧ Steps r.w b ∧ Steps r.f b

def Agree (r : Runs) (t : Clocks) : Prop :=
  r.a t.a = r.m t.m ∧ r.a t.a = r.w t.w ∧ r.a t.a = r.f t.f

def Tick (i j : Nat) : Prop := i ≤ j ∧ j ≤ i+1

/-- Each machine may wait or perform exactly one step. At least one
    machine advances. No prefix can be skipped, even on silent steps. -/
def Forward (t u : Clocks) : Prop :=
  Tick t.a u.a ∧ Tick t.m u.m ∧ Tick t.w u.w ∧ Tick t.f u.f ∧ t.sum < u.sum

theorem previous {h : History} {b n : Nat} (hh : Steps h b)
    (visibleStep : ¬(0 < n ∧ h (n-1) = h n)) :
    h (n-1) = prior (h n) := by
  cases n with
  | zero => simp [hh.1,prior,beginAt]
  | succ n => exact (hh.2 n).resolve_left (fun e => visibleStep ⟨Nat.zero_lt_succ _,e⟩)

theorem back {r : Runs} {b : Nat} {t : Clocks}
    (h : Consistent r b) (agree : Agree r t) (progress : 0 < t.sum) :
    ∃ p, Forward p t ∧ Agree r p := by
  obtain ⟨a,m,w,f⟩ := t
  obtain ⟨ha,hm,hw,hf⟩ := h
  change 0 < a+m+w+f at progress
  change r.a a = r.m m ∧ r.a a = r.w w ∧ r.a a = r.f f at agree
  by_cases sa : 0 < a ∧ r.a (a-1) = r.a a
  · refine ⟨⟨a-1,m,w,f⟩,by simp only [Forward,Tick,Clocks.sum]; omega,?_⟩
    simpa only [Agree,sa.2] using agree
  by_cases sm : 0 < m ∧ r.m (m-1) = r.m m
  · refine ⟨⟨a,m-1,w,f⟩,by simp only [Forward,Tick,Clocks.sum]; omega,?_⟩
    simpa only [Agree,sm.2] using agree
  by_cases sw : 0 < w ∧ r.w (w-1) = r.w w
  · refine ⟨⟨a,m,w-1,f⟩,by simp only [Forward,Tick,Clocks.sum]; omega,?_⟩
    simpa only [Agree,sw.2] using agree
  by_cases sf : 0 < f ∧ r.f (f-1) = r.f f
  · refine ⟨⟨a,m,w,f-1⟩,by simp only [Forward,Tick,Clocks.sum]; omega,?_⟩
    simpa only [Agree,sf.2] using agree
  refine ⟨⟨a-1,m-1,w-1,f-1⟩,by simp only [Forward,Tick,Clocks.sum]; omega,?_⟩
  simp only [Agree,previous ha sa,previous hm sm,previous hw sw,previous hf sf,
    ← agree.1,← agree.2.1,← agree.2.2,and_self]

/-- A single schedule witnesses the complete execution for every history. -/
def Aligned (r : Runs) (t : Clocks) : Prop :=
  ∃ last ≤ t.sum, ∃ path : Nat → Clocks,
    path 0 = zeroTime ∧ path last = t ∧
    (∀ n ≤ last, Agree r (path n)) ∧
    ∀ n < last, Forward (path n) (path (n+1))

theorem align {r : Runs} {b : Nat} (h : Consistent r b) (t : Clocks) (agree : Agree r t) :
    Aligned r t := by
  by_cases hz : t.sum = 0
  · have e : t = zeroTime := by
      obtain ⟨a,m,w,f⟩ := t
      simp only [Clocks.sum] at hz
      simp [zeroTime]
      omega
    exact ⟨0,Nat.zero_le _,fun _ => t,e,rfl,fun _ _ => agree,fun _ hn => by omega⟩
  obtain ⟨p,hp,ha⟩ := back h agree (by omega)
  have hlt := hp.2.2.2.2
  obtain ⟨last,hl,path,h0,he,hg,hf⟩ := align h p ha
  refine ⟨last+1,by omega,fun n => if n ≤ last then path n else t,by simp [h0],by simp [Nat.not_succ_le_self],?_,?_⟩
  · intro n hn
    dsimp only
    split
    · exact hg _ (by omega)
    · exact agree
  · intro n hn
    by_cases hw : n = last
    · subst n
      simpa [he,Nat.not_succ_le_self] using hp
    · simpa only [if_pos (show n ≤ last by omega),if_pos (show n+1 ≤ last by omega)]
        using hf n (by omega)
termination_by t.sum

theorem no_leap (ax : Clocks → Nat) (init : ax zeroTime = 0)
    (inc : ∀ p q, Forward p q → Tick (ax p) (ax q))
    {last : Nat} {path : Nat → Clocks}
    (hz : path 0 = zeroTime) (step : ∀ i < last, Forward (path i) (path (i+1)))
    (n : Nat) (bound : n ≤ ax (path last)) :
    ∃ i ≤ last, ax (path i) = n := by
  induction last with
  | zero =>
    rw [hz,init] at bound
    exact ⟨0,Nat.le_refl _,by rw [hz,init]; omega⟩
  | succ m ih =>
    by_cases h : n ≤ ax (path m)
    · obtain ⟨i, hi, same⟩ := ih (fun j hj => step j (by omega)) h
      exact ⟨i, by omega, same⟩
    · have hinc := (inc _ _ (step m (by omega))).2
      exact ⟨m+1,Nat.le_refl _,by omega⟩

def Covered (r : Runs) (t : Clocks) : Prop :=
    ∃ last ≤ t.sum, ∃ path : Nat → Clocks,
      path 0 = zeroTime ∧ path last = t ∧
      (∀ i < last, Forward (path i) (path (i+1))) ∧
      (∀ i ≤ last, Agree r (path i)) ∧
      (∀ n ≤ t.a, ∃ i ≤ last, (path i).a = n) ∧
      (∀ n ≤ t.m, ∃ i ≤ last, (path i).m = n) ∧
      (∀ n ≤ t.w, ∃ i ≤ last, (path i).w = n) ∧
      (∀ n ≤ t.f, ∃ i ≤ last, (path i).f = n)

theorem every_prefix {r : Runs} {t : Clocks} (h : Aligned r t) : Covered r t := by
  obtain ⟨last,bound,path,hz,he,hg,hs⟩ := h
  subst t
  exact ⟨last,bound,path,hz,rfl,hs,hg,
    no_leap Clocks.a rfl (fun _ _ h => h.1) hz hs,
    no_leap Clocks.m rfl (fun _ _ h => h.2.1) hz hs,
    no_leap Clocks.w rfl (fun _ _ h => h.2.2.1) hz hs,
    no_leap Clocks.f rfl (fun _ _ h => h.2.2.2.1) hz hs⟩

def pilotRuns (s : Subject) (xs : Array UInt8) (b : Nat) : Runs :=
  ⟨fun i => sourceNotice (air s xs b i),
   fun i => meterNotice (metered s xs b i),
   fun i => wasmNotice (wasm s xs b i),
   fun i => focused (execute s xs b i)⟩

def limits (xs : Array UInt8) : Clocks :=
  ⟨nAir xs,2*nAir xs,nWasm xs,7*nWasm xs⟩

theorem observed {t : Transition} {w : Config} (h : observe t = some w) :
    sourceNotice t = wasmNotice w := by
  cases t with
  | next => contradiction
  | done => simp [observe] at h; subst w; rfl
  | failed f => cases f <;> simp [observe] at h; subst w; rfl

theorem embedded (c : Config) : focused (embed c) = wasmNotice c := by
  rcases c with ⟨pc,f,tr⟩
  cases pc with
  | live => rfl
  | halt r => cases r <;> rfl

theorem same_finish (s : Subject) (xs : Array UInt8) (hx : xs.size ≤ 4096) (b : Nat) :
    Agree (pilotRuns s xs b) (limits xs) := by
  simp only [Agree,pilotRuns,limits]
  rw [finishes s xs hx b _ (Nat.le_refl _),embedded,wasm_result s xs hx b _ (Nat.le_refl _),
    metered_result s xs hx b _ (Nat.le_refl _)]
  exact ⟨rfl,observed (air_result s xs hx b _ (Nat.le_refl _)),
    observed (air_result s xs hx b _ (Nat.le_refl _))⟩

theorem coherent (s : Subject) (xs : Array UInt8) (hx : xs.size ≤ 4096) (b : Nat) :
    Covered (pilotRuns s xs b) (limits xs) ∧ (limits xs).sum ≤ 1819068 := by
  have histories : Consistent (pilotRuns s xs b) b :=
    ⟨source_history s xs b,meter_history s xs b,wasm_history s xs b,focused_history s xs b⟩
  refine ⟨every_prefix (align histories _ (same_finish s xs hx b)),?_⟩
  simp only [limits,Clocks.sum,nAir,nWasm]
  omega

/-- A suspension at a pending host request is distinct from refusal.
    The embedding has a single legal response for each remaining balance. -/
def Responds (r q : Redex) : Prop :=
  ∀ addr k labels ls vs, r.focus = .invokeHost addr k labels ls vs →
    addr = 0 ∧ ∃ tail, vs = .i32 1 :: tail ∧
      (focused r).refused = false ∧
      match r.credit with
      | 0 => q = ⟨.escape none (labels.length+1),0,r.events⟩ ∧ (focused q).refused = true
      | n+1 => q = ⟨.region k labels ls tail,n,.debit :: r.events⟩ ∧
          (focused q).refused = false

theorem pending (s : Subject) (xs : Array UInt8) (hx : xs.size ≤ 4096) (b n : Nat) :
    Responds (execute s xs b n) (execute s xs b (n+1)) := by
  have he : execute s xs b (n+1) = reduce (Spec.placed xs) (execute s xs b n) := by
    unfold execute
    rw [many_add]
    rfl
  rw [he]
  intro addr k lbl ls vs h
  obtain ⟨rfl,tail,rfl⟩ := host_only s xs hx b n h
  refine ⟨rfl,tail,rfl,?_⟩
  cases hr : execute s xs b n with
  | mk focus f tr =>
    rw [hr] at h
    change focus = _ at h
    subst focus
    cases f <;> exact ⟨rfl,rfl,rfl⟩

theorem reaches_debit (l : Layout) (xs : Array UInt8) (b : Nat) :
    ∃ k labels ls, (Spec.execute (.line l) xs b 10).focus = .invokeHost 0 k labels ls [.i32 1] := by
  cases l <;> exact ⟨_,_,_,rfl⟩

theorem split_debit (l : Layout) (xs : Array UInt8) (b : Nat) :
    focused (Spec.execute (.line l) xs b 10) = beginAt b ∧
    focused (Spec.execute (.line l) xs 0 11) = ⟨[],0,true⟩ ∧
    focused (Spec.execute (.line l) xs (b+1) 11) = ⟨[.debit],b,false⟩ := by
  cases l <;> exact ⟨rfl,rfl,rfl⟩

theorem refused_sticky {x y : Notice} (h : Moves x y) (p : x.refused = true) : x = y := by
  rcases h with e | e
  · exact e
  · subst x
    rcases y with ⟨es,f,b⟩
    cases b <;> cases es <;> first | contradiction | skip
    rename_i head _
    cases head <;> contradiction

theorem stays_refused {h : History} {b i j : Nat} (steps : Steps h b)
    (p : (h i).refused = true) (le : i ≤ j) : h i = h j := by
  induction le with
  | refl => rfl
  | @step n _ ih => exact ih.trans (refused_sticky (steps.2 n) (ih ▸ p))

def ExactRefusal (h : History) (s : Subject) (xs : Array UInt8) (b : Nat) : Prop :=
  ((∃ n, (h n).refused = true) ↔ b < need s xs) ∧
  ∀ i, (h i).refused = true → ∀ j ≥ i, h j = ⟨paid xs b,0,true⟩

theorem refusal_of_finish {h : History} {s : Subject} {xs : Array UInt8} {b : Nat}
    (steps : Steps h b) (limit : Nat)
    (fin : ∀ n ≥ limit, h n = wasmNotice (expected s xs b)) :
    ExactRefusal h s xs b := by
  have ends : (wasmNotice (expected s xs b)).refused = true ↔ b < need s xs := by
    cases s with
    | echo => simp [wasmNotice,expected,need]
    | line l =>
      simp only [expected,answer,need]
      split <;> simp [wasmNotice] <;> omega
  have at_end (i : Nat) (hi : (h i).refused = true) :
      h i = wasmNotice (expected s xs b) :=
    (stays_refused steps hi (Nat.le_add_right i limit)).trans (fin _ (by omega))
  constructor
  · constructor
    · rintro ⟨i,hi⟩
      exact ends.mp (by rw [← at_end i hi]; exact hi)
    · intro small
      exact ⟨limit,by rw [fin _ (Nat.le_refl _)]; exact ends.mpr small⟩
  · intro i hi j hj
    rw [← stays_refused steps hi hj,at_end i hi]
    have small := ends.mp (by rw [← at_end i hi]; exact hi)
    cases s with
    | echo => simp [need] at small
    | line l =>
      simp only [need] at small
      rw [expected,answer,if_neg (Nat.not_le_of_gt small)]
      rfl

def Refusals (r : Runs) (s : Subject) (xs : Array UInt8) (b : Nat) : Prop :=
  ExactRefusal r.a s xs b ∧ ExactRefusal r.m s xs b ∧
    ExactRefusal r.w s xs b ∧ ExactRefusal r.f s xs b

theorem refusals (s : Subject) (xs : Array UInt8) (hx : xs.size ≤ 4096) (b : Nat) :
    Refusals (pilotRuns s xs b) s xs b := by
  simp only [Refusals,pilotRuns]
  have ha := air_result s xs hx b
  refine ⟨refusal_of_finish (source_history s xs b) (nAir xs) (fun n hn => observed (ha n hn)),
    refusal_of_finish (meter_history s xs b) (2*nAir xs) ?_,
    refusal_of_finish (wasm_history s xs b) (nWasm xs) ?_,
    refusal_of_finish (focused_history s xs b) (7*nWasm xs) ?_⟩
  · intro n hn
    rw [metered_result s xs hx b n hn]
    exact observed (ha _ (Nat.le_refl _))
  · intro n hn
    rw [wasm_result s xs hx b n hn]
  · intro n hn
    rw [finishes s xs hx b n hn,embedded]



def Requests (s : Subject) (xs : Array UInt8) (b : Nat) : Prop :=
  match s with
  | .echo => ∀ n addr k lbl ls vs, (execute s xs b n).focus ≠ .invokeHost addr k lbl ls vs
  | .line _ =>
    (∃ k lbl ls, (execute s xs b 10).focus = .invokeHost 0 k lbl ls [.i32 1]) ∧
    focused (execute s xs b 10) = beginAt b ∧
    focused (execute s xs b 11) =
      match b with | 0 => ⟨[],0,true⟩ | f+1 => ⟨[.debit],f,false⟩

theorem requests (s : Subject) (xs : Array UInt8) (hx : xs.size ≤ 4096) (b : Nat) :
    Requests s xs b := by
  cases s with
  | line l =>
    refine ⟨reaches_debit l xs b,(split_debit l xs b).1,?_⟩
    cases b with
    | zero => exact (split_debit l xs 0).2.1
    | succ f => exact (split_debit l xs f).2.2
  | echo =>
    intro n addr k lbl ls vs h
    obtain ⟨_,_,_,_,reply⟩ := pending .echo xs hx b n _ _ _ _ _ h
    cases hc : (execute .echo xs b n).credit with
    | zero =>
      rw [hc] at reply
      have hbad := (refusals .echo xs hx b).2.2.2.1.mp ⟨n+1,reply.2⟩
      simp [need] at hbad
    | succ f =>
      rw [hc] at reply
      have suff := (chain_monotone (chain_reductions .echo xs b)
        (Nat.le_add_right (n+1) (7*nWasm xs))).1
      simp only [sample,finishes .echo xs hx b (n+1+7*nWasm xs) (by omega),reply.1] at suff
      have paidStep := suff.subset (List.mem_cons_self ..)
      simp [embed,expected] at paidStep

end Functional.Wasm.Schedule
