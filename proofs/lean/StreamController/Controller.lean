import StreamController.Device

namespace StreamController
open StreamLine StreamBudget

/-- The controller owns its frame. Discard a failed instruction and stop
    before applying any of its effects, retaining all earlier commits. -/
def act (g : Guest) (p : Policy) (f : Online.Frame) (m : Memory) (c : Pulse) :
    Option (Event × Online.Frame × List Call) := do
  guard (Granted p)
  let x ← select p m f.1 c
  let (u,cs) ← submit g p f x
  return (x,u,cs)

structure Run where
  frame : Online.Frame
  memory : Memory
  unused : List Pulse
  events : List Event := []
  calls : List Call := []
  deriving Repr, DecidableEq

def Run.log (r : Run) := {Online.close r.frame.2 with events := r.events, calls := r.calls}

def Run.prepend (x : Event) (cs : List Call) (r : Run) :=
  {r with events := x :: r.events, calls := cs ++ r.calls}

def play (g : Guest) (p : Policy) (f : Online.Frame) (m : Memory) : List Pulse → Run
  | [] => ⟨f,m,[],[],[]⟩
  | c::tail =>
    match act g p f m c with
    | none => ⟨f,m,c::tail,[],[]⟩
    | some (x,u,cs) => (play g p u (change m x) tail).prepend x cs

def start (i : Image) (e : Engine) (p : Policy) (b : Nat) (source : Bytes) :=
  play (invoke i e) p (beginRun p,.active b) {rest := source}

/-- Internal verification witness, including privileged test data.
    Never expose the journal, remaining source or grants to a guest. -/
structure Observation where
  record : Record
  memory : Memory
  unused : List Pulse
  deriving Repr, DecidableEq

def result (ctx : Context) (r : Run) : Observation :=
  ⟨⟨ctx,finish r.log r.frame.1⟩,r.memory,r.unused⟩

def drive (i : Image) (e : Engine) (p : Policy) (b : Nat)
    (source : Bytes) (cs : List Pulse) : Option Observation :=
  if checked i = true ∧ b < 2^64 then
    some (result (StreamBudget.bind i e p b) (start i e p b source cs))
  else none

def certify (i : Image) (e : Engine) (p : Policy) (b : Nat)
    (source : Bytes) (cs : List Pulse) (o : Observation) :=
  decide (drive i e p b source cs = some o ∧ o.unused = [])

def answer (i : Image) (e : Engine) (p : Policy) (b : Nat) (source : Bytes)
    (cs : List Pulse) (o : Observation) : Option Bytes :=
  if certify i e p b source cs o = true ∧ o.record.report.result = .normal (.stop .ok) then some o.memory.sink else none

variable {i : Image} {p : Policy} {b : Nat} {e : Engine} {f : Online.Frame}
  {m : Memory} {x : Event} {c : Pulse} {u : Online.Frame} {ls : List Call}
  {cs : List Pulse} {o : Observation} {source : Bytes}

theorem acted (h : checked i = true) :
    act (invoke i e) p f m c = some (x,u,ls) ↔ Granted p ∧
      select p m f.1 c = some x ∧ Online.feed p (invoke i e) f x = some (u,ls) := by
  by_cases a : Granted p
  · cases j : select p m f.1 c with
    | none => simp [act,guard,a,j]
    | some y =>
      cases k : Online.feed p (invoke i e) f y <;>
        simp [act,guard,a,j,submitted h a,k]
      all_goals rintro rfl <;> simp [k,Prod.ext_iff]
  · simp [act,guard,a,failure]

theorem collected (h : checked i = true) (e p f m cs) :
    let r := play (invoke i e) p f m cs
    Online.collect p (invoke i e) f r.events = some (r.frame.1,r.log) := by
  induction cs generalizing f m with
  | nil => simp [play,Run.log,Online.collect];cases f.2 <;> rfl
  | cons c cs ih =>
    cases a : act (invoke i e) p f m c with
    | none => simp [play,a,Run.log,Online.collect];cases f.2 <;> rfl
    | some next =>
      obtain ⟨x,u,ls⟩ := next
      have fed := ((acted h).mp a).2.2
      simp [play,a,Run.prepend,Online.collect,fed,ih,attach,Run.log]

theorem driven (run : drive i e p b source cs = some o) :
    checked i = true ∧ b < 2^64 ∧
    o = result (StreamBudget.bind i e p b) (start i e p b source cs) := by
  unfold drive at run
  split at run
  next good => exact ⟨good.1,good.2,(Option.some.inj run).symm⟩
  contradiction

theorem observed (run : drive i e p b source cs = some o) :
    Online.observe i e p b o.record.report.log.events = some o.record := by
  obtain ⟨h,word,rfl⟩ := driven run
  have k := collected h e p (beginRun p,.active b) {rest := source} cs
  change Online.observe i e p b (start i e p b source cs).events = _
  simp only [Online.observe,guard,if_pos (And.intro h word),start,Option.bind_eq_bind]
  simp [k,result]

end StreamController
