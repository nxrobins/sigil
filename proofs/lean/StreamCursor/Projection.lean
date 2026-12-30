import StreamCursor.Prefix
namespace StreamCursor
open StreamLine StreamController StreamBudget

def visible : Result → Result
  | .normal (.held n _ true) => .normal (.held n none true)
  | s => s

def project (o : Observation) : Reg × Ports × List Pulse × List Event × List Call :=
  let log := o.record.report.log
  ((visible o.record.report.result,log.left),ports log.events,o.unused,log.events,log.calls)

def summary (s : Session) := (s.pc,s.handles,s.unused,s.events,s.calls)

theorem terminal {r : Reg} {u : Run} (h : Align r u.frame) :
    r = (visible (finish u.log u.frame.1).result,u.log.left) := by
  rcases u with ⟨f,m,cs,ev,gs⟩
  change Align r f at h
  cases h with
  | low | ready => rfl
  | pending n t c b | held n t c b | stop _ b c => cases c <;> rfl

variable {i : Image} {e : Engine} {p : Policy} {b : Nat} {source : Bytes}
  {cs : List Pulse} {o : Observation}

theorem agrees (raw : Representable p)
    (run : StreamController.drive i e p b source cs = some o) :
    summary (session i e p b source cs) = project o ∧
    (session i e p b source cs).handles.memory source = o.memory := by
  obtain ⟨v,_,rfl⟩ := driven run
  obtain ⟨ev,gs,us,pc,handles,mem⟩ := paired_run v raw e b source cs
  have eq := terminal pc
  exact ⟨by unfold summary; rw [ev,gs,us,handles,eq];rfl,mem⟩

theorem history (raw : Representable p)
    (run : StreamController.drive i e p b source cs = some o) :
    let z := session i e p b source cs
    z.pc = (visible o.record.report.result,o.record.report.log.left) ∧
    z.handles = ports o.record.report.log.events ∧ z.unused = o.unused ∧
    z.events = o.record.report.log.events ∧ z.calls = o.record.report.log.calls := by
  simpa only [summary,project,Prod.mk.injEq] using (agrees raw run).1

theorem offsets (raw : Representable p)
    (run : StreamController.drive i e p b source cs = some o) :
    let z := session i e p b source cs
    z.handles.rd = (view z.events).received.length ∧
    z.handles.wr = (view z.events).written.length ∧
    source.take z.handles.rd = (view z.events).received ∧
    z.handles.output = (view z.events).written := by
  obtain ⟨_,h,_,es,_⟩ := history raw run
  dsimp only
  rw [es,h]
  exact positions (effects run).1

theorem retained (raw : Representable p)
    (run : StreamController.drive i e p b source cs = some o) :
    let z := session i e p b source cs
    z.handles.output <+: through source ∧ z.pc.2 + paid z.calls = b ∧
      requests z.events ≤ 2*z.handles.wr + 4 := by
  have h := Binding.resources run
  have eq := (agrees raw run).2
  have out : (session i e p b source cs).handles.output = o.memory.sink :=
    congrArg Memory.sink eq
  have wr := (offsets raw run).2.1
  have matchOut := (offsets raw run).2.2.2
  rw [←matchOut,out] at wr
  obtain ⟨pc,_,_,es,gs⟩ := history raw run
  dsimp only
  rw [out,wr,es,gs,pc]
  exact ⟨h.2.2.2,h.2.2.1,h.1⟩

end StreamCursor
