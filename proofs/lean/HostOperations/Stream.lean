import HostOperations.Link

namespace HostOperations
open ReadDisclosure ReadProvider

/-- Obtain the entire delivered source privately. An observable CSV
    prefix alone cannot justify a stream report or determine read-ahead. -/
def delivered (b : Package) (q : Policy) (x : Filter) (i : Input) : Option CsvRead.Bytes := do
  let _ ← compareRead b q x i
  let v ← observe i.fs i.config i.request i.budget i.evidence
  let .data _ xs := (i.exit v).result | none
  if xs.length < i.budget then some xs else none

def Origin (i : Input) (v : Reply) (xs : CsvRead.Bytes) :=
  CanDeliver i.fs i.config i.request i.arena i.budget i.evidence v xs ∧ xs.length < i.budget

variable {b : Package} {q : Policy} {x : Filter} {i : Input} {v : Reply}
  {xs ys : CsvRead.Bytes}

theorem source : delivered b q x i = some xs ↔
    ∃ v, Run b q x i v ∧ Origin i v xs := by
  constructor
  · intro h
    cases out : compareRead b q x i with
    | none => simp [delivered,out] at h
    | some view =>
      obtain ⟨v,run,_⟩ := read_iff.mp out
      cases eq : (i.exit v).result with
      | error => simp [delivered,out,run.valid.seen,eq] at h
      | data ptr bytes =>
        by_cases paid : bytes.length < i.budget
        · simp [delivered,out,run.valid.seen,eq,paid] at h
          subst xs
          exact ⟨v,run,(data_iff run.valid _).mp ⟨ptr,eq⟩,paid⟩
        · simp [delivered,out,run.valid.seen,eq,paid] at h
  · rintro ⟨v,run,ok,paid⟩
    have out := read_iff.mpr ⟨v,run,rfl⟩
    obtain ⟨_,eq⟩ := (data_iff run.valid xs).mpr ok
    simp [delivered,out,run.valid.seen,eq,paid]

theorem unique_source (run : Run b q x i v) (left : Origin i v xs) (right : Origin i v ys) :
    xs = ys := Option.some.inj ((source.mpr ⟨v,run,left⟩).symm.trans (source.mpr ⟨v,run,right⟩))

theorem header (run : Run b q x i v) (ok : Origin i v xs) :
    compareRead b q x i = some ⟨.ok (CsvRead.header xs) (xs.length+1),[]⟩ ∧
      HostEffects.Observed b.joint i.request (world i v) (memory i) i.budget xs := by
  have out := (reveal run.valid x.mode _ _).mpr ⟨xs,ok.1,ok.2,rfl,rfl⟩
  rw [emitted run.valid] at out
  exact ⟨read_iff.mpr ⟨v,run,(Option.some.inj out).symm⟩,
    HostEffects.observation run.link.models.checked (setup run.valid) run.valid.stability
      ((delivery run.valid.seen).mpr ok.1) ok.2⟩

/-- A separate granted pair of sessions. Source bytes are bound to
    the actual modeled transfer, never supplied by the stream reporter. -/
def verify (b : Package) (q : Policy) (x : Filter) (i : Input) (l engine p es ys) :=
  match delivered b q x i with
  | some bytes => HostEffects.accepts b.joint l engine p bytes es ys
  | none => false

variable {l : Functional.Pilot.Layout} {engine : StreamLine.Engine}
  {p : StreamLine.Policy} {es : List StreamLine.Event}

theorem verified : verify b q x i l engine p es ys = true ↔
    ∃ v bytes, Run b q x i v ∧ Origin i v bytes ∧
      HostEffects.CheckedTrace b.joint l engine p bytes es ys := by
  constructor
  · intro pass
    cases eq : delivered b q x i with
    | none => simp [verify,eq] at pass
    | some bytes =>
      obtain ⟨v,r,o⟩ := source.mp eq
      simp only [verify,eq,HostEffects.trace_iff] at pass
      exact ⟨v,bytes,r,o,pass⟩
  · rintro ⟨v,bytes,r,o,t⟩
    simp only [verify,source.mpr ⟨v,r,o⟩,HostEffects.trace_iff,t]

theorem consistent (pass : verify b q x i l engine p es ys = true) :
    ∃ n, compareRead b q x i = some ⟨.ok (CsvRead.header ys) (n+1),[]⟩ ∧
      (StreamLine.view es).written = ys ∧
      (∀ j, j <+: es → StreamLine.SoundPrefix p j ∧ (StreamLine.view j).written <+: ys) ∧
      (10 ∉ ys → (StreamLine.view es).received.length = n ∧
        StreamLine.EndRead (StreamLine.view es)) := by
  obtain ⟨v,bytes,run,ok,t⟩ := verified.mp pass
  refine ⟨bytes.length,?_,t.committed,?_,?_⟩
  · rw [t.exactOutput,HostEffects.header_through]; exact (header run ok).1
  · rw [t.exactOutput]; exact t.prefixLaw
  · intro miss
    exact ⟨congrArg List.length (t.evidence miss).1,(t.evidence miss).2⟩

theorem reject (del : delivered b q x i = some xs)
    (bad : ys ≠ StreamLine.through xs ∨ (StreamLine.view es).written ≠ ys ∨
      (10 ∉ ys ∧ (¬StreamLine.EndRead (StreamLine.view es) ∨
        (StreamLine.view es).received ≠ xs)) ∨ ¬(StreamLine.view es).received <+: xs) :
    verify b q x i l engine p es ys = false := by
  rw [verify,del]
  apply Bool.eq_false_iff.mpr
  intro pass
  have t := HostEffects.trace_iff.mp pass
  rcases bad with diff | lost | ⟨miss,no⟩ | wrong
  · exact diff t.exactOutput
  · exact lost t.committed
  · exact no.elim (· (t.evidence miss).2) (· (t.evidence miss).1)
  · exact wrong t.source.part

theorem required (run : Run b q x i v) (ok : Origin i v xs)
    (grant : StreamLine.Granted p) (schedule) {rounds} (enough : 2 * xs.length + 4 ≤ rounds) :
    ∃ es, HostEffects.Comparison b.joint i.request (world i v) (memory i) i.budget
        p schedule rounds xs es ∧
      ∀ l engine, verify b q x i l engine p es (StreamLine.through xs) = true := by
  obtain ⟨es,pair⟩ := run.link.models.together _ _ _ _ _ schedule _ _ (setup run.valid)
    run.valid.stability ((delivery run.valid.seen).mpr ok.1) ok.2 grant enough
  exact ⟨es,pair,fun _ _ => verified.mpr ⟨v,xs,run,ok,
    HostEffects.trace_iff.mp (HostEffects.required_trace pair.stream _ _)⟩⟩

end HostOperations
