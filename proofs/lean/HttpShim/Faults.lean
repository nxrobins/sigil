import HttpShim.Sound

namespace HttpShim
open HttpHost

def LocalCode (e : Int) : Prop := e = -400 ∨ e = -403 ∨ e = -413 ∨ e = -431 ∨ e = -500

theorem bounds {m cap x f} (h : FileWrite.copy m cap x = .error f) :
    f.code = -400 ∨ f.code = -413 := by
  unfold FileWrite.copy at h
  split at h <;> cases h
  rename_i eq
  unfold FileWrite.window at eq
  (repeat' split at eq) <;> cases eq <;> decide

theorem text_code {m cap x e} (h : readText m cap x = .deny e) : LocalCode e := by
  unfold readText at h
  (repeat' split at h) <;> cases h
  · rename_i f eq
    rcases bounds eq with a|a <;> simp [LocalCode,a]
  · exact .inl rfl

theorem scan_code {s n acc k xs e} (h : scan s n acc k xs = .deny e) :
    e = -400 ∨ e = -403 ∨ e = -500 := by
  induction n generalizing acc k xs with
  | zero => cases h; exact .inl rfl
  | succ n ih =>
    simp only [scan] at h
    (repeat' split at h) <;> first
      | exact ih h
      | (cases h <;> decide)
      | (rename_i eq; cases h <;> exact ih eq)

theorem fields_code {m x s k e} (h : (headers m x s k).2 = .deny e) : LocalCode e := by
  unfold headers at h
  (repeat' split at h)
  · cases h; simp [LocalCode]
  · rename_i eq; cases h; exact text_code eq
  · rename_i eq; cases h; rcases scan_code eq with t|t|t <;> simp [LocalCode,t]
  all_goals
    simp only [collect,Rows.decision] at h
    split at h <;> cases h
    exact .inl rfl

theorem body_code {m s u d e} (h : (load m s u d).2 = .deny e) : LocalCode e := by
  unfold load at h
  (repeat' split at h) <;> try contradiction
  all_goals first
    | (rename_i eq; cases h; rcases bounds eq with a|a <;> simp [LocalCode,a])
    | (simp only [submit] at h; split at h <;> cases h; apply fields_code; assumption)

theorem error_code {p g c e} (h : prepare p g c = .deny e) : LocalCode e := by
  rw [← agrees] at h
  unfold plan at h
  (repeat' split at h)
  · rename_i eq
    cases h; exact text_code eq
  · rename_i eq
    cases h
    unfold validate at eq
    (repeat' split at eq) <;> cases eq <;> simp [LocalCode]
  · exact body_code h
  · cases h; simp [LocalCode]

theorem local_result {pkg p g c v r fmt outer inner t view}
    (ok : verify pkg p g c v r fmt .localError outer inner = some (t,view)) :
    LocalCode view.code ∧ view.code < 0 ∧ view.after = c.input ∧
      diagnostic view = some ("tool returned error (" ++ toString (-view.code) ++ ")") := by
  obtain ⟨_,d,i⟩ := local_only.mp (verified.mp ok).2.1
  have h := error_code d
  have neg : view.code < 0 := by unfold LocalCode at h; omega
  exact ⟨h,neg,i,if_pos neg⟩

end HttpShim
