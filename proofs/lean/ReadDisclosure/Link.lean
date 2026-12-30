import ReadDisclosure.Hooks

namespace ReadDisclosure
open CsvRead ReadRuntime ReadProvider
open ReadStartup (Config Subject)

/-- Normal projections for the uninstrumented shim and for the trace
    macro with a static level, runtime level, interest and dynamic filter. -/
def hookPaths : List (List Nat) := [
  [0],
  [0,1,6,12,18],
  [0,1,2,3,4,6,12,18],
  [0,1,2,3,4,5,7,8,9,12,18],
  [0,1,2,3,4,5,7,8,10,11,12,18],
  [0,1,2,3,4,5,7,8,10,11,12,13,14,15,16,17,18]]

structure Program where
  guest : Subject
  returns : List (List Nat)
  trace : List (List Nat)

def accepts (p : Program) :=
  ReadStartup.accepts p.guest && decide (p.returns = routes ∧ p.trace = hookPaths)

def canonical : Program := ⟨ReadStartup.canonical,routes,hookPaths⟩

theorem exact {p} : accepts p = true ↔ p = canonical := by
  cases p
  simp [accepts,ReadStartup.exact,canonical]

structure Input where
  fs : Installation
  config : Config
  request : Request
  arena : Arena
  budget : Nat
  evidence : Evidence

def Input.host (i : Input) (v : Reply) :=
  v.host (pageState i.config i.request i.arena)

def Input.exit (i : Input) (v : Reply) := (path (i.host v) i.request).exit

def Input.heap (i : Input) (v : Reply) :=
  store (ReadStartup.prepared i.config.writes i.request).memory (i.exit v).result

def Input.signal (i : Input) (v : Reply) :=
  summarize i.budget (i.exit v).result

structure Valid (p : Program) (i : Input) (v : Reply) : Prop where
  pass : accepts p = true
  roots : rootsOK i.request = true
  category : i.request.category = true
  budget : i.budget < 18446744073709551616
  ready : ReadStartup.Ready i.config i.request
  seen : observe i.fs i.config i.request i.budget i.evidence = some v

def Input.run (i : Input) (p : Program) :=
  assess p.guest i.fs i.config i.request i.arena i.budget i.evidence

/-- Check the actual assessment and raw return before disclosing anything.
    A refused certificate or a pre-entry failure is outside this profile. -/
def check (p : Program) (i : Input) (m : Mode) : Option View := do
  guard (accepts p)
  let v ← observe i.fs i.config i.request i.budget i.evidence
  let .guest (.ran _ o _) ← i.run p | none
  let out ← post (i.heap v) i.budget o
  return ⟨out,listen m (hooks (i.exit v).journal)⟩

variable {p : Program} {i : Input} {v : Reply}

theorem Valid.guest (ok : Valid p i v) : ReadStartup.accepts p.guest = true :=
  (Bool.and_eq_true .. |>.mp ok.pass).1

theorem Valid.med (ok : Valid p i v) :
    mediate i.request ((i.host v).world i.request) = some (i.exit v).history :=
  mediation ok.category _

theorem Valid.agree (ok : Valid p i v) :
    i.run p = (invoke .csv i.request ((i.host v).world i.request)
      (ReadStartup.prepared i.config.writes i.request).memory i.budget).map
        ReadStartup.Result.guest :=
  ReadProvider.agreement ok.guest ok.roots ok.category ok.budget ok.ready ok.seen _

theorem Valid.execution (ok : Valid p i v) :
    i.run p = some (.guest (describe .csv i.budget (i.exit v).history)) := by
  rw [ok.agree, total, ok.med]; rfl

theorem Valid.report (ok : Valid p i v) :
    ∃ hist o y, i.run p = some (.guest (.ran hist o y)) ∧
      post (i.heap v) i.budget o = some (render (i.signal v)) ∧
      interpret o.spent y = render (i.signal v) ∧ (route o.stop).blocks ∈ p.returns := by
  have existsRun : ∃ h o y, describe .csv i.budget (i.exit v).history = .ran h o y := by
    unfold describe; split <;> exact ⟨_,_,_,rfl⟩
  obtain ⟨hist,o,y,eq⟩ := existsRun
  have ran := ok.execution
  rw [eq] at ran
  have inv := ran
  rw [ok.agree] at inv
  obtain ⟨answer,actual,equal⟩ := Option.map_eq_some_iff.mp inv
  cases equal
  refine ⟨hist,o,y,ran,post_agrees ok.med actual,?_,?_⟩
  · have claimed := prediction i.budget (i.exit v).history
    rw [eq] at claimed
    exact Option.some.inj claimed
  · rw [exact.mp ok.pass]; exact covered _

theorem emitted (ok : Valid p i v) (m) :
    check p i m = some (view m (i.signal v)) := by
  obtain ⟨_,_,_,ran,value,_⟩ := ok.report
  simp [check,guard,ok.pass,ok.seen,ran,value]
  unfold view Input.signal Input.exit
  rw [actual_hooks _ _ i.budget]

end ReadDisclosure
