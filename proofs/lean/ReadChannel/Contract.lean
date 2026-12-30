import ReadChannel.Transfer
namespace ReadChannel
open CsvRead ReadProvider

open ReadRuntime
variable {s : ReadStartup.Subject} {d : Scope} {q : State}
    {es : List ReadChannel.Event} {a : Arena} {expected ys : Bytes}

def fits (d : Scope) (a : Arena) (xs : Bytes) : Prop :=
  xs.length ≤ fileLimit ∧
  (allocate (pageState d.config d.request a) d.request.bump xs.length).status = .written

theorem match_source (runOK : accept s d es = some q) {ok}
    (done : q.io.phase = .closed ok) (a) :
    assessClosed s d a (sent es) es =
      assess s (image d es) d.config d.request a d.budget (history d es) := by
  simp [assessClosed,runOK,done,guard]

theorem completion (runOK : accept s d es = some q)
    (done : q.io.phase = .closed true) (room : fits d a (sent es)) :
    let xs := sent es
    ∃ hist, assessClosed s d a xs es = some (.guest (.ran hist
      ⟨if xs.length < d.budget then .result (packed d.request.bump (header xs).length)
        else .exhausted, min (xs.length+1) d.budget,
        (remember d.request.bump (xs.take d.budget)).reverse⟩
      (if xs.length < d.budget then .ok (header xs) else .fuel))) := by
  obtain ⟨pass,roots⟩ := approved runOK
  have final := recorded runOK done
  have req := (resolved.mp final).1
  have valid := (accepted.mp runOK).2
  have data := (needs_seal valid (.inl done)).2.2
  have ok : CanDeliver (image d es) d.config d.request a d.budget
      (history d es) (reply d q true) (sent es) := by
    refine ⟨d.queryName,absolute d.path,d.pair.reader,observed es,objectOf d,rfl,
      req,rfl,?_,rfl,?_,?_,room⟩
    · simp [reply,data]
    · simp [objectOf,image]
    exact (accounting valid).2.2.1.symm.trans data
  dsimp only
  rw [match_source runOK done]
  exact ⟨_,service pass roots final ok⟩

theorem exact (ys) :
    (∃ hist obs, assessClosed s d a expected es = some (.guest (.ran hist obs (.ok ys)))) ↔
    sent es = expected ∧ (∃ q, accept s d es = some q ∧ q.io.phase = .closed true) ∧
      fits d a expected ∧ expected.length < d.budget ∧ ys = header expected := by
  constructor
  · rintro ⟨hist,obs,got⟩
    obtain ⟨rfl,⟨r,b,ok,done⟩,run⟩ := finished got
    have seen := recorded ok done
    obtain ⟨_,_,v,xs,proof,deliver,lt,rfl⟩ :=
      (ReadProvider.result _).mp ⟨hist,obs,run⟩
    rw [seen] at proof
    cases proof
    obtain ⟨_,_,_,_,_,_,_,_,tx,_,_,_,small,store⟩ := deliver
    cases b with
    | false => contradiction
    | true =>
      have data := (needs_seal (accepted.mp ok).2 (.inl done)).2.2
      simp [reply,data] at tx
      obtain ⟨_,rfl⟩ := tx
      exact ⟨rfl,⟨r,ok,done⟩,⟨small,store⟩,lt,rfl⟩
  rintro ⟨rfl,⟨r,ok,done⟩,room,lt,rfl⟩
  obtain ⟨hist,res⟩ := completion ok done room
  rw [if_pos lt,if_pos lt] at res
  exact ⟨hist,_,res⟩

theorem failed_read (runOK : accept s d es = some q)
    (done : q.io.phase = .closed false) (a) :
    q.io.kept = (observed es).flatMap IO.payload ∧ q.io.kept <+: sent es ∧
      assessClosed s d a (sent es) es = some (.guest (.ran
        (CsvRead.finish (answer d.request d.queryName (objectOf d)
          (.interrupted (objectOf d) q.io.kept)) (.error .io))
        ⟨.result (-404),0,[]⟩ (.hostError 404))) := by
  have ⟨pass,roots⟩ := approved runOK
  have seen := recorded runOK done
  have out := Failures.partial_read pass roots seen
    (o:=objectOf d) (xs:=q.io.kept) rfl a
  rw [match_source runOK done]
  simpa [objectOf,image,history] using out

end ReadChannel
