import FileWrite.Safety

namespace FileWrite

def replies (j : Journal) := j.filterMap reply
def exits (n : Nat) (j : Journal) := j.filterMap (instrument n)

theorem reports (ms : List Mediation) (o xs ts) (n) :
    let a := serve o xs ts
    let j := ms.map Entry.mediate ++ .truncate o :: a.events.map Entry.io
    replies j = [a.status.code] ∧
    exits n j = [(a.status.code, if a.status.code = 0 then n else 0)] := by
  have metaR : (ms.map Entry.mediate).filterMap reply = [] := by
    induction ms <;> simp_all [reply]
  have metaE : (ms.map Entry.mediate).filterMap (instrument n) = [] := by
    induction ms <;> simp_all [instrument]
  simp only [replies,exits,List.filterMap_append,metaR,metaE,List.nil_append]
  induction ts generalizing xs with
  | nil =>
    rw [serve.eq_def]
    dsimp only
    split <;> simp [prepend,finish,reply,instrument]
  | cons t ts ih =>
    rw [serve.eq_def]
    dsimp only
    split
    · simp [finish,reply,instrument]
    · cases t <;> simp [prepend,finish,reply,instrument] at *
      · exact ih _
      · exact ih _

theorem fault_code (f : Fault) :
    f.code ∈ ([-400,-403,-404,-413,-500] : List Int) := by
  cases f <;> decide

theorem refusal (ms : List Mediation) (f traced n files) :
    let j := ms.map Entry.mediate ++ [.refused f traced]
    replies j = [f.code] ∧ exits n j = (if traced then [(f.code,0)] else []) ∧
    observed files j = files := by
  dsimp only
  rw [observed_append,unchanged]
  refine ⟨?_,?_,rfl⟩
  · induction ms with
    | nil => rfl
    | cons _ _ ih => exact ih
  · induction ms with
    | nil => cases traced <;> rfl
    | cons _ _ ih => exact ih

variable {r : Request} {w : World} {o : Object} {xs : Bytes} {ts : List Turn}

theorem completes_call (au : Authorized r w o xs) (op : w.openUnix o.path = .createdOrTruncated o)
    (progressing : Progressing ts) (files) :
    replies (history r w ts) = [0] ∧ exits xs.length (history r w ts) = [(0,xs.length)] ∧
    observed files (history r w ts) = replaceAt files o xs := by
  obtain ⟨hr,hw⟩ := required progressing o xs
  have trace := reports (mediate r w).mediation o xs ts xs.length
  dsimp only at trace
  rw [completes progressing] at trace
  unfold history
  simp only [admitted au op,tail]
  exact ⟨trace.1,trace.2,by rw [post hr,hw]⟩

theorem no_rollback (g : (mediate r w).result = .transfer o xs)
    (bad : (serve o xs ts).status ≠ .ok) (files) :
    let committed := writes (serve o xs ts).events
    replies (history r w ts) = [-500] ∧ exits xs.length (history r w ts) = [(-500,0)] ∧
    committed <+: xs ∧ committed ≠ xs ∧
    observed files (history r w ts) = replaceAt files o committed := by
  have a := conforms o xs ts
  have trace := reports (mediate r w).mediation o xs ts xs.length
  have code : (serve o xs ts).status.code = -500 := by
    cases e : (serve o xs ts).status <;> first | rfl | exact (bad e).elim
  dsimp only at trace
  rw [code] at trace
  unfold history
  simp only [g,tail]
  exact ⟨trace.1,trace.2,(failure a bad).1,(failure a bad).2,post a ..⟩

theorem only_success (stable : Stable r w) (h : replies (history r w ts) = [0]) (files) :
    ∃ o xs, Authorized r w o xs ∧ observed files (history r w ts) = replaceAt files o xs ∧
      exits xs.length (history r w ts) = [(0,xs.length)] := by
  unfold history at h ⊢
  cases g : (mediate r w).result with
  | early f | reject f =>
    simp only [g,tail] at h
    have hn : f.code ≠ 0 := by cases f <;> decide
    first
      | rw [(refusal _ f false 0 files).1] at h; exact (hn (List.cons.inj h).1).elim
      | rw [(refusal _ f true 0 files).1] at h; exact (hn (List.cons.inj h).1).elim
  | transfer o xs =>
    have au := (transferred stable g).1
    have a := conforms o xs ts
    by_cases eq : (serve o xs ts).status = .ok
    · unfold Checks at a
      rw [eq] at a
      have trace := reports (mediate r w).mediation o xs ts xs.length
      dsimp only at trace
      rw [eq] at trace
      simp only [g,tail]
      exact ⟨o,xs,au,by rw [post a,success a],trace.2⟩
    · have impossible := (no_rollback g eq files).1
      unfold history at impossible
      rw [h] at impossible
      contradiction

end FileWrite
