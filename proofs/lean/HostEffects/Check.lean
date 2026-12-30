import HostEffects.Failures

namespace HostEffects

/-- Check the whole inventory before reporting a scoped model success. -/
def verify (b : Bundle) (l engine p xs es ys) :=
  check b && accepts b l engine p xs es ys

theorem verified {b l engine p xs es ys} :
    verify b l engine p xs es ys = true ↔ Valid b ∧ CheckedTrace b l engine p xs es ys := by
  simp only [verify,Bool.and_eq_true,valid,trace_iff]

open HostSources HostSources.Coupling in
def DrawPrivacy : Prop :=
  ∀ g h i j, kind g = kind h → shape i = shape j →
    ∀ (ps : List Pair) k, k <+: entries (sequenceView g i (ps.map (req true))) →
      k <+: entries (sequenceView h j (ps.map (req false))) ∧
      k.filterMap visible <+: (entries (sequenceView h j (ps.map (req false)))).filterMap visible

structure Model (b : Bundle) : Prop where
  checked : Valid b
  coverage : ∀ row ∈ inventory, lookup b "ffi" row.name row.arity = row.model
  families : ∀ f, Laws b f
  draws : DrawPrivacy
  read : ∀ r w mem fuel, ReadLaw b r w mem fuel
  outcomes : ∀ r w mem fuel, Placed r mem fuel → r.category = true → Failures b r w mem fuel
  line : ∀ l, StreamLine.Guarantee (b.line l)
  together : Composes b
  reports : ∀ p (xs : Bytes) schedule rounds, StreamLine.Granted p → 2 * xs.length + 4 ≤ rounds →
    ∃ es, ∀ l engine, StreamLine.emit (b.line l) engine p schedule rounds xs = some es ∧
      verify b l engine p xs es (StreamLine.through xs) = true

theorem sound {b} : check b = true ↔ Model b := by
  constructor
  · intro pass
    have ok := valid.mp pass
    refine ⟨ok,lookup_complete ok,laws ok,?_,read_law ok,?_,
      fun l => StreamLine.guarantee (ok.line l).2,compare_runs ok,?_⟩
    · exact fun _ _ _ _ same shape => HostSources.Coupling.arbitrary_cut same shape
    · exact fun _ _ _ _ placed cat => failures ok placed cat _
    · intro p xs schedule rounds grant enough
      obtain ⟨es,s⟩ := shared ok grant schedule enough
      exact ⟨es,fun l engine => ⟨(s.engines l engine).1,
        by simp [verify,pass,required_trace s l engine]⟩⟩
  · exact fun h => valid.mpr h.checked

theorem no_fallback {b} (h : ¬Valid b) :
    (∀ m name arity, lookup b m name arity = none) ∧
    ∀ l engine p xs es ys, verify b l engine p xs es ys = false := by
  have bad := Bool.eq_false_iff.mpr (mt valid.mp h)
  simp [lookup,verify,bad]

theorem reject_stream (b l engine p xs es ys)
    (bad : ys ≠ StreamLine.through xs ∨ (StreamLine.view es).written ≠ ys ∨
      (10 ∉ ys ∧ (¬StreamLine.EndRead (StreamLine.view es) ∨
        (StreamLine.view es).received ≠ xs))) :
    verify b l engine p xs es ys = false := by
  simp [verify,rejects b l engine p xs es ys bad]

end HostEffects
