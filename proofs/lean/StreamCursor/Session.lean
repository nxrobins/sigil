import StreamCursor.Dispatch
namespace StreamCursor
open StreamLine StreamController StreamBudget

structure Mark where
  rd : Nat
  wr : Nat
  pc : Reg
  deriving Repr, DecidableEq

def mark (d : Ports) (r : Reg) : Mark := ⟨d.rd,d.wr,r⟩

structure Session where
  pc : Reg
  handles : Ports
  unused : List Pulse
  events : List Event
  calls : List Call
  marks : List Mark
  deriving Repr, DecidableEq

def freeze (r : Reg) (d : Ports) (cs : List Pulse) : Session :=
  ⟨r,d,cs,[],[],[mark d r]⟩

def prepend (r : Reg) (d : Ports) (x : Event) (ls : List Call) (z : Session) :=
  {z with events:= x::z.events, calls:= ls ++ z.calls, marks:= mark d r :: z.marks}

/-- One row per entered state, including the final state after early exit.
    Both offsets advance at commit, before a reply or any subsequent error. -/
def execute (g : Guest) (p : Policy) (source : Bytes) (r : Reg) (d : Ports) :
    List Pulse → Session
  | [] => freeze r d []
  | c::cs =>
    match dispatch g p (source.drop d.rd) r c with
    | none => freeze r d (c::cs)
    | some (x,u,ls) => prepend r d x ls (execute g p source u (d.commit x) cs)

def session (i : Image) (e : Engine) (p : Policy) (b : Nat) (source : Bytes) :=
  execute (invoke i e) p source (opened p b) {}

def Matches (source : Bytes) (d : Ports) (z : Session) (r : Run) :=
  z.events = r.events ∧ z.calls = r.calls ∧ z.unused = r.unused ∧
  Align z.pc r.frame ∧ z.handles = r.events.foldl Ports.commit d ∧
  z.handles.memory source = r.memory

variable {p : Policy} {i : Image} {e : Engine} {r : Reg} {f : Online.Frame}
    {d : Ports} {source : Bytes}

theorem lockstep (v : checked i = true) (a : Granted p) (yes : gate p)
    (rel : Align r f) (room : d.valid source) (cs) :
    Matches source d (execute (invoke i e) p source r d cs)
      (play (invoke i e) p f (d.memory source) cs) := by
  induction cs generalizing r f d with
  | nil => exact ⟨rfl,rfl,rfl,rel,rfl,rfl⟩
  | cons c cs ih =>
    have pair := dispatch_ok v a yes rel e (d.memory source) c
    change Paired (dispatch (invoke i e) p (source.drop d.rd) r c) _ at pair
    cases l : dispatch (invoke i e) p (source.drop d.rd) r c <;>
      cases h : act (invoke i e) p f (d.memory source) c <;>
      rw [l,h] at pair
    · simp only [execute,play,l,h]; exact ⟨rfl,rfl,rfl,rel,rfl,rfl⟩
    · cases pair
    · cases pair
    cases pair with
    | @emit x u k ls link =>
      have physical := produced a ((acted v).mp h).2.1
      obtain ⟨next,eq⟩ := moved room physical
      obtain ⟨ev,gs,us,pc,handles,mem⟩ := ih link next
      simp only [execute,play,l,h,←eq]
      exact ⟨congrArg (x :: ·) ev,congrArg (ls ++ ·) gs,us,pc,handles,mem⟩

theorem paired_run (v : checked i = true) (raw : Representable p) (e b source cs) :
    Matches source {} (session i e p b source cs) (start i e p b source cs) := by
  by_cases a : Granted p
  · have yes := (gate_ok raw).mpr a
    unfold session start
    rw [opened,if_pos yes,beginRun,if_pos a]
    exact lockstep v a yes (Align.ready ..) ⟨Nat.zero_le _,rfl⟩ cs
  have no := mt (gate_ok raw).mp a
  cases cs with
  | nil =>
    simp only [session,opened,if_neg no,start,beginRun,if_neg a]
    exact ⟨rfl,rfl,rfl,.stop _ _ false,rfl,rfl⟩
  | cons c cs =>
    simp only [session,opened,if_neg no,start,beginRun,if_neg a,execute,idle,play]
    have halt : act (invoke i e) p (.stop .denied,.active b) {rest:=source} c = none := by
      simp [act,guard,a,failure]
    rw [halt]
    exact ⟨rfl,rfl,rfl,.stop _ _ false,rfl,rfl⟩

end StreamCursor
