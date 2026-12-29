import ReadChannel.Authority
namespace ReadChannel
open CsvRead ReadProvider

open ReadRuntime

/-- This finite sequence is derived from writer commits. It is used only
    as the source for replay of the earlier single-handle semantics. -/
def image (d : Scope) (es : List ReadChannel.Event) : Installation :=
  ⟨d.root,d.table,d.changes,fun key => if key = d.pair.reader.key then sent es else []⟩

def history (d : Scope) (es : List ReadChannel.Event) :=
  Evidence.resolved d.queryName (absolute d.path) (some (.held d.pair.reader (observed es)))

def objectOf (d : Scope) : Object := ⟨d.path,d.pair.reader.key⟩

def reply (d : Scope) (q : State) (ok : Bool) : Reply :=
  ⟨some (d.queryName,objectOf d), if ok then .complete (objectOf d) q.io.kept
    else .interrupted (objectOf d) q.io.kept⟩

variable {s : ReadStartup.Subject} {d : Scope} {q : State}
    {es : List ReadChannel.Event} {success : Bool}

theorem recorded (runOK : accept s d es = some q) (done : q.io.phase = .closed success) :
    observe (image d es) d.config d.request d.budget (history d es) =
      some (reply d q success) := by
  obtain ⟨⟨a,gate⟩,run⟩ := accepted.mp runOK
  obtain ⟨_,hit,_,_,req,valid,grant,safe,_⟩ := opened.mp gate
  have key := (binding gate).1
  have read : IO.replay d.path d.pair.reader (sent es) (observed es) =
      some (reply d q success).tx := by
    rw [IO.replay,project run,Option.bind_some]
    cases success <;> simp [IO.finish,done,reply,objectOf]
  unfold history
  apply resolved.mpr
  refine ⟨req,d.path,a,(reply d q success).tx,render valid,hit,granted.mpr ⟨grant,?_⟩,?_⟩
  · have init : follow (image d es).table (image d es).root d.path = some a := hit
    apply (held init).mpr
    exact ⟨safe,key,by simpa [image] using read⟩
  simp [reply,objectOf,key]

theorem approved (runOK : accept s d es = some q) :
    ReadStartup.accepts s = true ∧ rootsOK d.request = true := by
  obtain ⟨⟨_,gate⟩,_⟩ := accepted.mp runOK
  have yes := opened.mp gate
  exact ⟨yes.1,yes.2.2.2.1⟩

def assessClosed (s : ReadStartup.Subject) (d : Scope) (a : Arena)
    (expected : Bytes) (es : List ReadChannel.Event) : Option ReadStartup.Result := do
  let q ← accept s d es
  guard (sent es = expected)
  match q.io.phase with
  | .closed _ => assess s (image d es) d.config d.request a d.budget (history d es)
  | _ => none

theorem finished {a expected out}
    (got : assessClosed s d a expected es = some out) :
    sent es = expected ∧
    (∃ q ok, accept s d es = some q ∧ q.io.phase = .closed ok) ∧
      assess s (image d es) d.config d.request a d.budget (history d es) = some out := by
  cases h : accept s d es with
  | none => simp [assessClosed,h] at got
  | some q =>
    by_cases eq : sent es = expected
    · cases ph : q.io.phase <;> simp [assessClosed,h,eq,ph] at got
      exact ⟨eq,⟨q,_,rfl,ph⟩,got⟩
    simp [assessClosed,h,guard,eq,failure] at got

end ReadChannel
