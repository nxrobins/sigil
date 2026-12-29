import StreamBudget.Stability
import StreamBudget.Simultaneous

namespace StreamBudget
open StreamLine

/-- Compute once from the trusted selection, checked image and independently
    supplied event history. Rejection cases can then reuse the same value.
    No cached decision or external receipt is an input to this computation. -/
def review (i : Image) (engine : Engine) (p : Policy) (b : Nat)
    (es : List Event) : Option Record := do
  if checked i = true ∧ b < 2^64 ∧ cut b es = es then
    let s ← replay p es
    return ⟨bind i engine p b,finish (ledger b es) s⟩
  else none

theorem equivalent {i engine p b es r} :
    review i engine p b es = some r ↔ check i engine p b es r = true := by
  rw [bound,accepted]
  cases r with
  | mk ctx out =>
    unfold review
    split
    next valid =>
      cases h : replay p es with
      | none => simp
      | some s => simp [valid.1,valid.2.1,valid.2.2,eq_comm]
    next no =>
      constructor
      · intro h;contradiction
      · rintro ⟨_,a,c,d,_⟩;exact False.elim (no ⟨a,c,d⟩)

theorem changed {i engine p b es r} (ok : review i engine p b es = some r)
    {other} (ne : r ≠ other) : check i engine p b es other = false :=
  Bool.eq_false_iff.mpr fun yes => ne (unique (equivalent.mp ok) yes)

theorem rejects_suffix {i engine p b es r} (ok : review i engine p b es = some r)
    (no : r.report.result = .exhausted) {tail} (extra : tail ≠ []) :
    review i engine p b (es ++ tail) = none := by
  cases h : review i engine p b (es ++ tail) with
  | none => rfl
  | some other =>
    have stop := no_suffix (bound.mp (equivalent.mp ok)).2 no extra other.report
    rw [(bound.mp (equivalent.mp h)).2] at stop
    contradiction

theorem refuses_output {i engine p b es r ys} (yes : accepts i engine p b es r ys = true)
    {other} (bad : other ≠ ys) : accepts i engine p b es r other = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  exact bad ((reported hit).2.2.2.2.1.trans (reported yes).2.2.2.2.1.symm)

end StreamBudget
