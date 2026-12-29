import CsvRead.Check

namespace CsvRead
open Event

variable {r : Request} {w : World} {s : String} {o : Object} {h : History}

/-- This projection retains lookup metadata and the observable return
    code. A denied request requires no assumption about the next open. -/
def mediationOnly : Event → Bool
  | .read _ | .received _ | .bump .. | .write .. => false
  | _ => true

theorem restricted (m : mediate r w = some h) (deny : ∀ s o, ¬Allowed r w s o)
    {es} (cut : es <+: h.events) : ∀ e ∈ es, mediationOnly e = true := by
  obtain ⟨_,law⟩ := exact_history.mp m
  intro e member
  have seen := cut.subset member
  cases law with
  | reading ok _ => exact False.elim (deny _ _ ok)
  | _ =>
    cases e <;> first | rfl | simp [finish,prelude] at seen

theorem denied (cat : r.category = true) (lim : r.input.length ≤ pathLimit)
    (txt : r.text = some s) (look : w.lookup s = some o) (absent : r.allows o.path = false)
    (mem b) :
    invoke .csv r w mem b = some (.ran
      (finish (prelude r s o false) (.error .forbidden)) ⟨.result (-403),0,[]⟩ (.hostError 403)) :=
  host_error .csv mem b (exact_history.mpr ⟨cat,
    .denied lim txt look (by rw [← allows_iff,absent]; decide)⟩) (e := .forbidden) rfl

theorem missing (cat : r.category = true) (lim : r.input.length ≤ pathLimit)
    (txt : r.text = some s) (look : w.lookup s = none) (mem b) :
    invoke .csv r w mem b = some (.ran
      (finish [.call r.input,canonicalize s,resolved none] (.error .unresolved))
        ⟨.result (-404),0,[]⟩ (.hostError 404)) :=
  host_error .csv mem b (exact_history.mpr ⟨cat,.missing lim txt look⟩) (e := .unresolved) rfl

theorem interrupted {xs} (cat : r.category = true) (ok : Allowed r w s o)
    (partialRead : w.fetch o.path = .interrupted o xs) (mem b) :
    invoke .csv r w mem b = some (.ran
      (finish (answer r s o (.interrupted o xs)) (.error .io))
        ⟨.result (-404),0,[]⟩ (.hostError 404)) :=
  host_error .csv mem b (exact_history.mpr ⟨cat,.reading ok (.short partialRead)⟩) (e := .io) rfl

theorem failed_copy {xs} (cat : r.category = true) (ok : Allowed r w s o)
    (transfer : w.fetch o.path = .complete o xs) (size : xs.length ≤ fileLimit)
    (failed : w.store = .afterBump) (mem b) :
    invoke .csv r w mem b = some (.ran
      (finish (answer r s o (.complete o xs) ++ [bump r.bump (r.bump + xs.length)]) (.error .copy))
        ⟨.result (-500),0,[]⟩ (.hostError 500)) :=
  host_error .csv mem b (exact_history.mpr ⟨cat,.reading ok (.copy transfer size failed)⟩)
    (e := .copy) rfl

/-- Fuel exhaustion does not undo the authorized read and guest copy. -/
theorem unpaid {xs} (cat : r.category = true) (ok : Allowed r w s o)
    (transfer : w.fetch o.path = .complete o xs) (size : xs.length ≤ fileLimit)
    (written : w.store = .written) (mem b) (low : b ≤ xs.length) :
    invoke .csv r w mem b = some (.ran
      (finish (answer r s o (.complete o xs) ++
        [bump r.bump (r.bump + xs.length),write r.bump xs]) (.data r.bump xs))
      ⟨.exhausted,b,(remember r.bump (xs.take b)).reverse⟩ .fuel) := by
  have pay := from_file .csv mem b
    (exact_history.mpr ⟨cat,.reading ok (.success transfer size written)⟩)
    (p := r.bump) (xs := xs) rfl
  simpa [expected,Nat.not_lt.mpr low,Nat.min_eq_right (Nat.le_succ_of_le low)] using pay

/-- Any identity mismatch, including a partial read of the wrong object,
    contradicts safety at a cut that ends before the host replies. -/
theorem switched {a} (ok : Allowed r w s o) (opened : (w.fetch o.path).opened = some a)
    (change : a ≠ o) :
    ¬ Safe r w (answer r s o (w.fetch o.path)) := by
  intro safe
  obtain ⟨s',o',other,e,_,same⟩ := safe.2 (w.fetch o.path) (by simp [answer])
  have text : s' = s := Option.some.inj (other.decoded.symm.trans ok.decoded)
  subst s'
  have obj : o' = o := Option.some.inj (other.resolved.symm.trans ok.resolved)
  exact change ((same a opened).trans obj)

end CsvRead
