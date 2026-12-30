import ReadDisclosure.Limits

namespace ReadDisclosure
open CsvRead ReadRuntime ReadProvider

/-- Until a handle is held, no file contents enter the check. Once held, only the selected snapshot can affect replay. -/
def Relevant (e : Evidence) (f g : Installation) :=
  match e with
  | .quiet | .missing _ => True
  | .resolved _ _ op =>
    f.root = g.root ∧ f.table = g.table ∧
    match op with
    | some (.held h _) => f.changes = g.changes ∧ f.source h.key = g.source h.key
    | _ => True

theorem transfer_same {f g : Installation} {s wire op}
    (agree : Relevant (.resolved s wire op) f g) (rs p t) :
    ReadProvider.authorize f rs p t op = ReadProvider.authorize g rs p t op := by
  have ⟨root,table,rest⟩ := agree
  cases op with
  | none => rfl
  | some o =>
    cases o with
    | failed => rfl
    | held h es =>
      have ⟨edits,source⟩ := rest
      simp [ReadProvider.authorize,transfer,table,root,edits,source]

theorem observe_same {f g : Installation} {e} (agree : Relevant e f g) (c r b) :
    observe f c r b e = observe g c r b e := by
  cases e with
  | quiet | missing => rfl
  | resolved s wire attempt =>
    have ⟨root,table,_⟩ := agree
    simp only [observe,table,root,transfer_same agree]

theorem isolation {i : Input} {g}
    (agree : Relevant i.evidence i.fs g) (p m) :
    check p i m = check p {i with fs := g} m := by
  simp only [check,Input.run,ReadProvider.assess,observe_same agree]
  rfl

theorem denial_independent {i : Input} (denied : Blocked i) (source edits p m) :
    check p i m = check p {i with fs := {i.fs with source := source, changes := edits}} m := by
  apply isolation
  obtain ⟨s,wire,why⟩ := denied
  rw [why]; exact ⟨rfl,rfl,trivial⟩

theorem missing_independent {i : Input} {s} (no : i.evidence = .missing s) (g p m) :
    check p i m = check p {i with fs := g} m := by
  apply isolation
  rw [no]; trivial

end ReadDisclosure
