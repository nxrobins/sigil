import StreamCursor.Rows
namespace StreamCursor
open StreamLine StreamBudget StreamController

/-- Compare a batch of candidate observations against one fresh replay.
    The expected argument must be computed internally. -/
def matchesRun (expected : Option Claim) (candidate : Claim) :=
  decide (expected = some candidate ∧ candidate.trace.unused = [])

theorem repeated (i e ws z) :
    matchesRun (capture i e ws) z = verifyClaim i e ws z := rfl

theorem same_decision {i : Image} {e : Engine} {p : Policy} {b : Nat} {source : Bytes}
    {cs : List Pulse} {ws : List Nat} {z : Claim} {o : Observation}
    (parsed : Words.parse ws = some (p,b,source,cs))
    (made : capture i e ws = some z)
    (run : StreamController.drive i e p b source cs = some o) :
    verifyClaim i e ws z = certify i e p b source cs o ∧
    output i e ws z = answer i e p b source cs o := by
  obtain ⟨v,_,_⟩ := driven run
  obtain ⟨raw,_,_⟩ := decoded parsed
  have eq : z = ⟨StreamBudget.bind i e p b,ws,session i e p b source cs⟩ := by
    simp [capture,parsed,v,guard] at made
    exact made.symm
  have ⟨pc,_,rest,_⟩ := history raw run
  have out : (session i e p b source cs).handles.output = o.memory.sink :=
    congrArg Memory.sink (agrees raw run).2
  have same : verifyClaim i e ws z = certify i e p b source cs o := by
    rw [Bool.eq_iff_iff, exact_claim, certified]
    simp [made,run]
    rw [eq]; exact iff_of_eq (congrArg (· = []) rest)
  exact ⟨same,by unfold output answer;rw [same,eq];simp only [pc,succeeds,out]⟩

theorem decision {i : Image} {e : Engine} {p : Policy} {b : Nat} {source : Bytes}
    {cs : List Pulse} {ws : List Nat} {z : Claim} {o : Observation} {ys}
    (parsed : Words.parse ws = some (p,b,source,cs))
    (made : capture i e ws = some z)
    (run : StreamController.drive i e p b source cs = some o) :
    output i e ws z = some ys ↔
      o.unused = [] ∧ o.record.report.result = .normal (.stop .ok) ∧ ys = through source := by
  rw [(same_decision parsed made run).2]
  constructor
  · intro h
    have info := sound h
    refine ⟨info.2.2.2.2.2,?_,info.2.1⟩
    unfold answer at h
    split at h
    next ok => exact ok.2
    contradiction
  · rintro ⟨used,ok,rfl⟩
    simp [answer,certified.mpr ⟨run,used⟩,ok,(exactly run ok).2.1]

end StreamCursor
