import ReadProvider.Progress

namespace ReadProvider
open CsvRead

/-- Synthetic fixture keys can be moved below one common directory.
    Both sides have to carry the same prefix. -/
theorem under_base (top base p : Path) :
    matchesRoot (top ++ base) (top ++ p) = matchesRoot base p := by
  induction top with
  | nil => rfl
  | cons x top ih => simp [matchesRoot,ih]

theorem moved (top p : Path) (roots : List Path) :
    first (top ++ p) (roots.map (top ++ ·)) = (first p roots).map (top ++ ·) := by
  induction roots with
  | nil => rfl
  | cons x roots ih =>
    simp only [List.map_cons,first,under_base,ih]
    split <;> rfl

theorem relocation (top p : Path) (r : Request) :
    ({r with roots := r.roots.map (top ++ ·)} : Request).allows (top ++ p) = r.allows p := by
  rw [← grants,← grants]
  simp [moved]

theorem wrong_role {s f c r a b name wire op}
    (no : ∀ p, parse wire = some p → r.allows p = false) :
    assess s f c r a b (.resolved name wire (some op)) = none := by
  cases result : assess s f c r a b (.resolved name wire (some op)) with
  | none => rfl
  | some out =>
    obtain ⟨_,_,_,seen,_⟩ := checked.mp result
    obtain ⟨_,p,_,_,decoded,_,grant,_⟩ := resolved.mp seen
    exact False.elim (Bool.false_ne_true ((no p decoded).symm.trans (granted.mp grant).1))

theorem invalid_root {r : Request} (cat : r.category = true) {root}
    (installed : root ∈ r.roots) (bad : normal root = false) (s f c a b e) :
    assess s f c r a b e = none := by
  cases result : assess s f c r a b e with
  | none => rfl
  | some value =>
    have h := (decoded.mp (canonical_roots result cat root installed)).1
    rw [bad] at h
    contradiction

end ReadProvider
