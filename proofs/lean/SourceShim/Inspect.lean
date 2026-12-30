import SourceShim.Guest

namespace SourceShim
open HostSources
open ReadDisclosure (Decision)

inductive Port where
  | clock | discarded | finalDraw
  deriving Repr, DecidableEq

abbrev Signals := List (String × Trace)

/-- One invocation can cross two FFI boundaries. A cut in the second
    wrapper has to include the whole first call, including its reply.
    The optional code is the current wrapper's return, never the later
    guest allocation, tool result, or an early diagnostic. -/
structure Record where
  port : Port
  prior : List Visit
  seen : List Visit
  time : List Tick
  draws : List Action
  signals : Signals
  reply : Option Int
  deriving DecidableEq, Repr

def report (i : Invocation) (h : Filter) (p : Port) (vs : List Visit) : Record :=
  match p with
  | .clock =>
    let j := timeLog i.grants i.wall vs
    ⟨p,[],vs,j,[],clockSignals h j,(timeAt i.grants i.wall vs).map Int64.toInt⟩
  | .discarded =>
    let d := i.discard
    let j := d.log vs
    ⟨p,[],vs,[],j,drawSignals h j,(d.result vs).map Result.code⟩
  | .finalDraw =>
    let d := i.finalDraw
    let two := i.tool = .next
    let first := if two then i.discard.path else []
    let j := (if two then i.discard.log first else []) ++ d.log vs
    ⟨p,first,vs,[],j,drawSignals h j,(d.result vs).map Result.code⟩

def applies (t : Tool) : Port → Bool
  | .clock => t == .clock
  | .discarded => t == .next
  | .finalDraw => t != .clock

def path (i : Invocation) : Port → List Visit
  | .clock => timePath i.grants i.wall
  | .discarded => i.discard.path
  | .finalDraw => i.finalDraw.path

def inspect (b : Package) (i : Invocation) (h : Filter) (x : Record) :=
  linked b && i.prepared && applies i.tool x.port &&
    x.seen.isPrefixOf (path i x.port) && decide (x = report i h x.port x.seen)

variable {b : Package} {i : Invocation} {h : Filter} {x : Record}

theorem acceptance : inspect b i h x = true ↔
    b = canonical ∧ i.prepared = true ∧ applies i.tool x.port = true ∧
    x.seen <+: path i x.port ∧ x = report i h x.port x.seen := by
  simp only [inspect,Bool.and_eq_true,List.isPrefixOf_iff_prefix,exact_package,decide_eq_true_eq]
  simp only [and_assoc]

theorem accepts {p vs} (ok : linked b = true) (yes : i.prepared = true)
    (mode : applies i.tool p = true) (part : vs <+: path i p) (h) :
    inspect b i h (report i h p vs) = true := by
  apply acceptance.mpr
  cases p <;> exact ⟨exact_package.mp ok,yes,mode,part,rfl⟩

theorem complete_iff (accepted : inspect b i h x = true) :
    x.reply.isSome = true ↔ x.seen = path i x.port := by
  obtain ⟨_,_,_,part,eq⟩ := acceptance.mp accepted
  rw [congrArg Record.reply eq]
  cases p : x.port <;> rw [p] at part
  · simp [report,timeAt,terminal part,path,timePath]
  · simp [report,Plan.result,terminal part,path,Plan.path]
  · simp [report,Plan.result,terminal part,path,Plan.path]

theorem carries (accepted : inspect b i h x = true)
    (next : i.tool = .next) (last : x.port = .finalDraw) :
    x.prior = i.discard.path ∧
    x.draws = i.discard.complete.log ++ i.finalDraw.log x.seen ∧
    i.finalDraw = predict i.discard.complete.next i.discard.complete.after i.lastCall i.arg := by
  obtain ⟨_,_,_,_,eq⟩ := acceptance.mp accepted
  rw [last] at eq
  rw [congrArg Record.prior eq,congrArg Record.draws eq]
  simp [report,next,Plan.log,Plan.path,(executes _).2,Plan.complete,interpret,threaded next]

structure Review where
  timing : Decision := .pending
  authority : Decision := .pending
  sizes : Decision := .pending
  residual : Decision := .pending
  tracing : Decision := .pending

def permits (q : Review) :=
  q.timing == .allow && q.authority == .allow && q.sizes == .allow &&
    q.residual == .allow && q.tracing == .allow

def compare (b : Package) (i : Invocation) (q : Review) (h : Filter) (x : Record) := do
  guard (permits q && inspect b i h x && (x.port != Port.discarded))
  return (← x.reply,x.signals)

theorem pending (b i h x) : compare b i {} h x = none := rfl

theorem compared {q y} (ok : compare b i q h x = some y) :
    permits q = true ∧ inspect b i h x = true ∧ x.port ≠ .discarded ∧
    x.seen = path i x.port ∧ x.reply = some y.1 ∧ y.2 = x.signals := by
  simp only [compare,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,yes,c,reply,eq⟩ := ok
  have good : permits q = true ∧ inspect b i h x = true ∧ x.port ≠ .discarded := by
    simpa [guard,and_assoc] using yes
  cases eq
  exact ⟨good.1,good.2.1,good.2.2,(complete_iff good.2.1).mp (by simp [reply]),reply,rfl⟩

end SourceShim
