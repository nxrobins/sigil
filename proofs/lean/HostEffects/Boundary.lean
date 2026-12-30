import HostEffects.Compare
import StreamLine.Examples
import FileWrite.Examples

namespace HostEffects
open StreamLine

/-- Validate a report against a specified source in addition to the
    observed trace. Without a received LF, all source bytes must appear. -/
def accepts (b : Bundle) (l : Functional.Pilot.Layout) (engine : Engine) (p : Policy)
    (source : Bytes) (es : List Event) (ys : Bytes) : Bool :=
  let received := (view es).received
  acceptsOutput (b.line l) engine p es ys &&
    received.isPrefixOf source && (received.contains 10 || decide (received = source))

variable {b : Bundle} {l : Functional.Pilot.Layout} {engine : Engine} {p : Policy}
  {xs ys : Bytes} {es : List Event}

theorem accepts_iff : accepts b l engine p xs es ys = true ↔
    acceptsOutput (b.line l) engine p es ys = true ∧ From xs es := by
  simp only [accepts,Bool.and_eq_true,List.isPrefixOf_iff_prefix,
    Bool.or_eq_true,List.contains_iff_mem,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h,part⟩,ends⟩
    exact ⟨h,part,fun absent _ => ends.resolve_left absent⟩
  · rintro ⟨h,part,eof⟩
    refine ⟨⟨h,part⟩,?_⟩
    by_cases hit : 10 ∈ (view es).received
    · exact Or.inl hit
    · obtain ⟨_,_,_,answer,last⟩ := accepted_output h
      exact Or.inr (eof hit (last (by rw [answer,through_lf]; exact hit)))

structure CheckedTrace (b : Bundle) (l : Functional.Pilot.Layout)
    (engine : Engine) (p : Policy) (xs : Bytes) (es : List Event) (ys : Bytes) : Prop where
  accepted : execute (b.line l) engine p es = some (.stop .ok)
  exactOutput : ys = through xs
  committed : (view es).written = ys
  source : From xs es
  evidence : 10 ∉ ys → (view es).received = xs ∧ EndRead (view es)
  prefixLaw : ∀ a, a <+: es → SoundPrefix p a ∧ (view a).written <+: through xs

theorem trace_iff : accepts b l engine p xs es ys = true ↔ CheckedTrace b l engine p xs es ys := by
  rw [accepts_iff]
  constructor
  · rintro ⟨h,source⟩
    obtain ⟨exec,writes⟩ := of_decide_eq_true h
    obtain ⟨_,_,_,eq,last⟩ := accepted_output h
    refine ⟨exec,through_source h source,writes,source,?_,
      fun _ cut => through_cut exec source.part cut⟩
    intro noLF
    exact ⟨source.endRead (by rw [eq,through_lf] at noLF; exact noLF) (last noLF),last noLF⟩
  · intro c
    exact ⟨decide_eq_true ⟨c.accepted,c.committed⟩,c.source⟩

theorem rejects (b l engine p xs es ys)
    (bad : ys ≠ through xs ∨ (view es).written ≠ ys ∨
      (10 ∉ ys ∧ (¬EndRead (view es) ∨ (view es).received ≠ xs))) :
    accepts b l engine p xs es ys = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have law := trace_iff.mp h
  rcases bad with diff | lost | ⟨miss,no⟩
  · exact diff law.exactOutput
  · exact lost law.committed
  · exact no.elim (fun n => n (law.evidence miss).2) (fun n => n (law.evidence miss).1)

theorem required_trace {schedule fuel} (s : Shared b p schedule fuel xs es) (l engine) :
    accepts b l engine p xs es (through xs) = true :=
  accepts_iff.mpr ⟨(s.engines l engine).2,s.origin⟩

/- A local EOF after one byte can describe a valid one-byte source.
    The very same replies cannot certify a longer two-byte source. -/
open StreamLine.Examples in
theorem premature_example (ok : Valid b) (l engine) :
    let es := boot ++ turn {} 1 (.read 7 4) [65] ++ turn {} 2 (.write 11 [65]) [65] ++
      turn {} 3 (.read 7 4) [] ++ closed
    acceptsOutput (b.line l) engine policy es [65] = true ∧
    accepts b l engine policy [65] es [65] = true ∧
    accepts b l engine policy [65,66] es [65] = false := by
  simp only [accepts,acceptsOutput,correspondence (ok.line l).2,eof]
  decide +kernel

end HostEffects
