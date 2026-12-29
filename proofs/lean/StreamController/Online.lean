import StreamBudget.Witness
namespace StreamController.Online
open StreamLine StreamBudget

/-- Only a protocol state and one tagged remaining balance are carried
    between events. The collector below records outputs for comparison. -/
inductive Meter where
  | active (b : Nat)
  | settling (b : Nat)
  | exhausted (b : Nat)
  deriving DecidableEq, Repr

abbrev Frame := State × Meter

def tick (guest : Guest) : Meter → Event → Option (Meter × List Call)
  | .exhausted _, _ => none
  | .settling b, _ => some (.settling b,[])
  | .active b, e => do
    if e = .cancel then return (.settling b,[])
    match getRead e with
    | none => return (.active b,[])
    | some (n,xs) =>
      let z ← guest xs b
      let next := if z.answer.isSome then Meter.active z.remaining else Meter.exhausted z.remaining
      return (next,[⟨n,b,xs,z⟩])

def feed (p : Policy) (g : Guest) (f : Frame) (e : Event) :
    Option (Frame × List Call) := do
  let next ← step p f.1 e
  let (m,cs) ← tick g f.2 e
  return ((next,m),cs)

def close : Meter → Log
  | .active b | .settling b => ⟨[],[],b,false⟩
  | .exhausted b => ⟨[],[],b,true⟩

def collect (p : Policy) (g : Guest) (f : Frame) : List Event → Option (State × Log)
  | [] => some (f.1,close f.2)
  | e :: es => do
    let (next,cs) ← feed p g f e
    let (s,t) ← collect p g next es
    return (s,attach e cs t)

def whole (p : Policy) (g : Guest) (s : State) (b : Nat) (es : List Event) :
    Option (State × Log) := do
  let t ← run p s es
  let r ← meter g b es
  if r.events = es then return (t,r)
  none

variable (p : Policy) (g : Guest) (s : State) (b : Nat) (es : List Event)

theorem quiet : collect p g (s,.settling b) es =
    (run p s es).map fun t => (t,Log.mk es [] b false) := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    cases h : step p s e with
    | none => simp [collect,feed,h,run]
    | some r =>
      cases k : run p r es <;> simp [collect,feed,h,run,tick,ih,k,attach]

theorem closed (e : Event) : collect p g (s,.exhausted b) (e::es) = none := by
  cases h : step p s e <;> simp [collect,feed,tick,h]

theorem together : collect p g (s,.active b) es = whole p g s b es := by
  induction es generalizing s b with
  | nil => simp [collect,whole,close,run,meter]
  | cons e es ih =>
    cases h : step p s e with
    | none => simp [collect,feed,h,whole,run]
    | some u =>
      by_cases gone : e = .cancel
      · subst e
        cases k : run p u es <;> simp [collect,feed,tick,h,quiet,whole,meter,run,k,attach]
      rw [collect,whole,meter,run,h]
      cases read : getRead e with
      | none =>
        cases r : run p u es <;> cases m : meter g b es <;>
          simp [feed,h,tick,gone,read,ih,whole,attach,r,m]
        split <;> simp_all
      | some pair =>
        obtain ⟨n,xs⟩ := pair
        cases call : g xs b with
        | none => simp [feed,h,tick,gone,read,call]
        | some z =>
          by_cases ans : z.answer.isSome = true
          · cases r : run p u es <;> cases m : meter g z.remaining es <;>
              simp [feed,h,tick,gone,read,ih,whole,attach,call,ans,r,m]
            split <;> simp_all
          · cases es with
            | nil => simp [collect,feed,h,tick,gone,read,run,call,ans,attach,close]
            | cons a rest => simp [feed,h,tick,gone,read,call,ans,closed]

def observe (i : Image) (e : Engine) (p : Policy) (b : Nat) (es : List Event) :
    Option Record := do
  guard (checked i = true ∧ b < 2^64)
  let (s,l) ← collect p (invoke i e) (beginRun p,.active b) es
  return ⟨StreamBudget.bind i e p b,finish l s⟩

variable {p b es} {i : Image} {e : Engine} {r : Record}

theorem agrees : observe i e p b es = some r ↔ check i e p b es r = true := by
  cases r with
  | mk ctx out =>
    rw [bound]
    unfold verify inspect observe
    rw [together]
    by_cases good : checked i = true ∧ b < 2^64
    · cases a : run p (beginRun p) es <;> cases k : meter (invoke i e) b es <;>
        simp [whole,replay,a,k,guard,good.1,good.2,finish]
      split
      next eq =>
        simp only [Option.bind_some,Option.some.injEq,Record.mk.injEq]
        constructor
        · rintro ⟨rfl,rfl⟩;exact ⟨rfl,rfl,eq⟩
        · rintro ⟨rfl,rfl,_⟩;exact ⟨rfl,rfl⟩
      next ne =>
        simp only [Option.bind_none,reduceCtorEq,false_iff]
        rintro ⟨_,rfl,eq⟩;exact ne eq
    · simp [guard,good,failure]

theorem same (i e p b es) : observe i e p b es = review i e p b es := by
  cases onl : observe i e p b es with
  | some r => exact (equivalent.mpr (agrees.mp onl)).symm
  | none =>
    cases rev : review i e p b es with
    | none => rfl
    | some r => rw [agrees.mpr (equivalent.mp rev)] at onl;contradiction

def offer (p : Policy) : Frame → Option Event
  | (.ready n t,.active _) => some (.ask n (request p t))
  | _ => none

theorem halt (x : Event) :
    offer p (s,.exhausted b) = none ∧ feed p g (s,.exhausted b) x = none := by
  cases s <;> simp [offer,feed,tick]

theorem late (x : Event) {next cs} (ok : feed p g (s,.settling b) x = some (next,cs)) :
    offer p (s,.settling b) = none ∧ next.2 = .settling b ∧ cs = [] ∧
    offer p next = none := by
  cases h : step p s x with
  | none => simp [feed,h] at ok
  | some t =>
    simp [feed,h,tick] at ok
    obtain ⟨rfl,rfl⟩ := ok
    cases s <;> cases t <;> simp [offer]

theorem cancel {next cs} (ok : feed p g (s,.active b) .cancel = some (next,cs)) :
    next.2 = .settling b ∧ cs = [] ∧ offer p next = none := by
  cases h : step p s .cancel with
  | none => simp [feed,h] at ok
  | some t =>
    simp [feed,h,tick] at ok
    obtain ⟨rfl,rfl⟩ := ok
    cases t <;> simp [offer]

theorem unique {f next cs n op} (ok : feed p g f (.ask n op) = some (next,cs))
    (on : f.2 = .active b) :
    offer p f = some (.ask n op) ∧ cs = [] := by
  obtain ⟨u,m⟩ := f
  change m = _ at on
  subst m
  cases u <;> simp [feed,step,tick,getRead,offer] at *
  split at ok <;> simp_all

theorem protocol {f x next cs} (ok : feed p g f x = some (next,cs)) :
    step p f.1 x = some next.1 := by
  cases h : step p f.1 x with
  | none => simp [feed,h] at ok
  | some t =>
    cases k : tick g f.2 x with
    | none => simp [feed,h,k] at ok
    | some pair =>
      simp [feed,h,k] at ok
      obtain ⟨rfl,rfl⟩ := ok
      rfl

theorem stopped {next cs} (ok : feed p g (s,.active b) .cancel = some (next,cs)) :
    Cancelling next.1 ∧ next.2 = .settling b ∧ cs = [] ∧ offer p next = none :=
  ⟨cancel_step (protocol g ok),cancel g s ok⟩

theorem settlement {x next cs} (c : Cancelling s)
    (ok : feed p g (s,.settling b) x = some (next,cs)) :
    Settlement x ∧ Cancelling next.1 ∧ next.2 = .settling b ∧ cs = [] ∧ offer p next = none :=
  ⟨(settling c (protocol g ok)).1,(settling c (protocol g ok)).2,(late g s x ok).2⟩

theorem unpaid {x next cs n xs} (get : getRead x = some (n,xs))
    (z : Sample) (no : z.answer = none) (call : g xs b = some z)
    (ok : feed p g (s,.active b) x = some (next,cs)) :
    cs = [⟨n,b,xs,z⟩] ∧ next.2 = .exhausted z.remaining ∧
    offer p next = none ∧ ∀ event, feed p g next event = none := by
  have pass := protocol g ok
  have ne : x ≠ .cancel := by intro eq;cases eq;contradiction
  obtain ⟨u,m⟩ := next
  change step p s x = some u at pass
  simp [feed,pass,tick,get,ne,no,call] at ok
  obtain ⟨rfl,rfl⟩ := ok
  exact ⟨rfl,rfl,(halt g u .cancel).1,fun e => (halt g u e).2⟩

end StreamController.Online
