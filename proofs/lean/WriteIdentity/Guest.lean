import WriteIdentity.Receipt

namespace WriteIdentity
open FileWrite
open HostOperations (Package linked)

/-- Evaluate the fixed research image in the one-call model. This is
    a pure function. No host function or policy is installed. -/
def assess (b : Package) (f : System) (j : Job) (e : Observation) (xs : Bytes)
    (ts : List Turn) : Option Report := do
  guard (HostOperations.bound b && decide (xs.length ≤ bodyCap))
  let z ← observe f j e
  invoke b.joint.write (j.input xs) j.reads j.writes (z.world j) ts

variable {b : Package} {f : System} {j : Job} {e : Observation} {xs : Bytes}
  {d : Destination} {h : Handle} {log : List Ticket} {status : Status} {z : Route}
  {ts : List Turn}

theorem returns {v} (model : HostOperations.Linked b) (size : xs.length ≤ bodyCap)
    (ok : observe f j e = some z) (reply : replies (journal j z xs ts) = [v]) :
    assess b f j e xs ts = some ⟨journal j z xs ts,v,(j.input xs).mem,(j.input xs).bump⟩ := by
  have writer : b.joint.write = template := of_decide_eq_true model.models.checked.write
  simp [assess,guard,linked.mpr model,size,ok,writer]
  exact abi (input (evidence ok).1 size) reply

theorem completed (pass : screen b f j e xs log = some (d,h,.stopped status)) :
    let z := Route.found d (.opened h)
    let committed := writes (log.map Ticket.event)
    ∃ ts, serve d.obj xs ts = ⟨log.map Ticket.event,status⟩ ∧
      assess b f j e xs ts =
        some ⟨journal j z xs ts,status.code,(j.input xs).mem,(j.input xs).bump⟩ ∧
      HostEffects.Written b.joint (j.sink f z) d.obj xs ts status.code committed ∧
      ledger f.files (journal j z xs ts) = put f.files h.key committed ∧
      ((status = .ok ∧ status.code = 0 ∧ committed = xs) ∨
       (status ≠ .ok ∧ status.code = -500 ∧ committed <+: xs ∧ committed ≠ xs)) := by
  obtain ⟨ok,ts,service⟩ := finished.mp pass
  obtain ⟨s,wire,k,_,verified⟩ := found.mp ok.observation
  have runs := (passes.mp pass).2
  have writer : b.joint.write = template := of_decide_eq_true ok.package.models.checked.write
  have eq := after_open verified ok.size ts
  rw [service] at eq
  have report := reports (preamble s d) d.obj xs ts xs.length
  rw [service] at report
  have ans : replies (journal j (.found d (.opened h)) xs ts) = [status.code] :=
    by rw [eq]; exact report.1
  dsimp only
  refine ⟨ts,service,returns ok.package ok.size ok.observation ans,?_,?_,?_⟩
  · refine ⟨?_,ans,HostEffects.permitted (ready verified) ok.size,?_,?_,retained (accounted runs)⟩
    · rw [writer]; exact abi (input verified.valid ok.size) ans
    · change observed _ (journal _ _ _ _) = _
      rw [eq]; exact post runs ..
    · change exits _ (journal _ _ _ _) = _
      rw [eq]; exact report.2
  · rw [eq]; exact (scope pass).2.2.2.2.2 s
  · by_cases g : status = .ok
    · exact .inl ⟨g,by rw [g]; rfl,success (by rw [g] at runs; exact runs)⟩
    · exact .inr ⟨g,by cases status <;> first | rfl | contradiction,failure runs g⟩

theorem full (model : HostOperations.Linked b)
    (obs : observe f j e = some (.found d (.opened h)))
    (size : xs.length ≤ bodyCap) (progress : Progressing ts) :
    let z := Route.found d (.opened h)
    assess b f j e xs ts = some ⟨journal j z xs ts,0,(j.input xs).mem,(j.input xs).bump⟩ ∧
    ledger f.files (journal j z xs ts) = put f.files h.key xs := by
  obtain ⟨s,wire,k,_,ver⟩ := found.mp obs
  have all := HostEffects.write_all model.models.checked (ready ver) size progress
  obtain ⟨runs,complete⟩ := required progress d.obj xs
  refine ⟨returns model size obs all.2.1,?_⟩
  rw [after_open ver size]
  exact (account (d:=d) runs f.files s).trans (by rw [complete,(opened ver).1.key])

def refusalOf : Route → Option (Fault × Bool)
  | .missing => some (.unresolved,false)
  | .noName => some (.noName,false)
  | .found _ .denied => some (.denied,true)
  | .found _ .loop => some (.noFollow,true)
  | .found _ .failed => some (.openIO,true)
  | .found _ (.opened _) => none

theorem refused_journal (obs : observe f j e = some z) (size : xs.length ≤ bodyCap)
    {fault traced} (early : refusalOf z = some (fault,traced)) (ts) :
    ∃ ms : List Mediation,
      journal j z xs ts = ms.map Entry.mediate ++ [.refused fault traced] := by
  obtain ⟨valid,name,text⟩ := evidence obs
  have dec : decode (j.request xs).guest = .ok (name,xs) :=
    input_decoded _ (input valid size) size name text
  cases z with
  | missing | noName =>
    cases early
    simp only [journal,history,mediate,dec,Route.world,text,if_true,Route.lookup,tail]
    exact ⟨_,rfl⟩
  | found t a =>
    obtain ⟨s,wire,k,_,ok⟩ := found.mp obs
    have auth : (j.request xs).allows t.obj.path = a.allowed :=
      (grants j t xs).symm.trans ok.auth
    cases a with
    | denied => cases early; exact ⟨_,(decline ok size ts).1⟩
    | loop | failed =>
      cases early
      refine ⟨preamble s t,?_⟩
      rw [journal,history,mediate,decoded ok size]
      simp only [destination ok,auth]
      simp [Attempt.allowed,Route.world,Route.result,Destination.obj,tail,preamble]
    | opened fd => contradiction

theorem refused (model : HostOperations.Linked b) (obs : observe f j e = some z)
    (size : xs.length ≤ bodyCap) {fault traced}
    (early : refusalOf z = some (fault,traced)) (ts) :
    let record := journal j z xs ts
    assess b f j e xs ts = some ⟨record,fault.code,(j.input xs).mem,(j.input xs).bump⟩ ∧
    exits xs.length record = (if traced then [(fault.code,0)] else []) ∧
    observed (project f.names f.files) record = project f.names f.files ∧
    (∀ p, p <+: record → ledger f.files p = f.files) ∧
    screen b f j e xs log = none := by
  obtain ⟨ms,eq⟩ := refused_journal obs size early ts
  have result := refusal ms fault traced xs.length (project f.names f.files)
  refine ⟨returns model size obs (by rw [eq]; exact result.1),?_,?_,?_,?_⟩
  · rw [eq]; exact result.2.1
  · rw [eq]; exact result.2.2
  · intro p cut
    rw [eq] at cut
    rcases prefix_split cut with part | ⟨ys,rfl,part⟩
    · obtain ⟨as,rfl,_⟩ := map_cut part
      simpa [ledger] using prefix_metadata f.files as []
    · rw [prefix_metadata]
      rw [List.prefix_cons_iff] at part
      rcases part with rfl | ⟨r,rfl,last⟩
      · rfl
      · simp at last; subst r; rfl
  · cases check : screen b f j e xs log with
    | none => rfl
    | some val =>
      obtain ⟨dst,fd,q⟩ := val
      have foundObs := (passes.mp check).1.observation
      cases Option.some.inj (obs.symm.trans foundObs)
      contradiction

end WriteIdentity
