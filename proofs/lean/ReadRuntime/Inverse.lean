import ReadRuntime.Claims

namespace ReadRuntime
open CsvRead

variable {h : Host} {r : Request} {m : Memory} {a : Artifact} {b : Nat}

theorem loaded {p n xs} (copy : copyOut m p n = some xs) : Holds m p xs := by
  induction n generalizing p xs with
  | zero =>
    simp [copyOut] at copy
    simp [copy,Holds]
  | succ n ih =>
    simp only [copyOut,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at copy
    obtain ⟨v,first,tail,rest,rfl⟩ := copy
    intro i y got
    cases i with
    | zero => simpa [first] using got
    | succ j =>
      rw [show p+j.succ = p+1+j by omega]
      exact ih rest j y got

theorem bound {report} (seen : verify a r h m b = some report) : a = reference := by
  apply Classical.byContradiction
  intro diff
  rw [mismatch diff] at seen
  contradiction

theorem refusal : verify a r h m b = some .refused ↔ a = reference ∧ r.category = false := by
  constructor
  · intro stopped
    refine ⟨bound stopped,?_⟩
    have pass := exact.mpr (bound stopped)
    cases c : r.category
    · rfl
    · simp [verify,guard,c,pass,run,resumeGuest] at stopped
      split at stopped
      · split at stopped <;> simp [Option.bind_eq_some_iff] at stopped
      · cases stopped
  · rintro ⟨ok,cat⟩
    exact category (exact.mpr ok) cat h m b

theorem prerequisites {hist obs out} (seen : verify a r h m b = some (.ran hist obs out)) :
    a = reference ∧ Placed h.arena r m ∧ b < 18446744073709551616 ∧ r.category = true := by
  have ok := bound seen
  have pass := exact.mpr ok
  cases cat : r.category with
  | false => rw [category pass cat] at seen; cases seen
  | true =>
    by_cases limits : h.arena.pages ≤ 256 ∧ r.bump ≤ h.arena.size ∧ b < 18446744073709551616
    · cases read : copyOut m 1024 r.input.length with
      | none => simp [verify,guard,pass,cat,limits,read] at seen
      | some xs =>
        by_cases same : xs = r.input
        · subst xs
          exact ⟨ok,⟨limits.1,limits.2.1,loaded read⟩,limits.2.2,rfl⟩
        · simp [verify,guard,pass,cat,limits,read,same] at seen; cases seen
    · simp [verify,guard,pass,cat,limits] at seen; cases seen

theorem answer_iff (stable : Stable (h.world r) r) (ys) :
    (∃ hist obs, verify a r h m b = some (.ran hist obs (.ok ys))) ↔
      a = reference ∧ Placed h.arena r m ∧ b < 18446744073709551616 ∧
        ∃ xs, Delivered r (h.world r) xs ∧ xs.length < b ∧ ys = header xs := by
  constructor
  · rintro ⟨hist,obs,seen⟩
    obtain ⟨eq,pos,paid,_⟩ := prerequisites seen
    exact ⟨eq,pos,paid,((sound.mp (exact.mpr eq)).guest h r m b pos paid stable).2.2 ys |>.mp
      ⟨hist,obs,seen⟩⟩
  · rintro ⟨eq,pos,paid,result⟩
    exact (((sound.mp (exact.mpr eq)).guest h r m b pos paid stable).2.2 ys).mpr result

end ReadRuntime
