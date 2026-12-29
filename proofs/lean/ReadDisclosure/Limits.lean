import ReadDisclosure.Policy

namespace ReadDisclosure
open CsvRead ReadRuntime ReadProvider

variable {p : Program} {i : Input} {v : Reply}

theorem exhausted (ok : Valid p i v) (n) :
    i.signal v = .exhausted n ↔
    ∃ xs, CanDeliver i.fs i.config i.request i.arena i.budget i.evidence v xs ∧
      i.budget ≤ xs.length ∧ n = i.budget := by
  simp only [← data_iff ok,Input.signal,summarize]
  cases (i.exit v).result with
  | error e => simp
  | data ptr xs =>
    by_cases funds : xs.length < i.budget
    · simp [funds, Nat.not_le.mpr funds]
    · simp [funds,Nat.le_of_not_lt funds,eq_comm]

theorem failure (i : Input) (v : Reply) (why : Failure) :
    i.signal v = .failure why ↔
    ∃ e, (provider i.request ((i.host v).world i.request)).result = .error e ∧
      collapse e = why := by
  rw [← correspondence]
  change summarize _ (i.exit v).result = _ ↔ ∃ e, (i.exit v).result = _ ∧ _
  cases (i.exit v).result with
  | error e => simp [summarize]
  | data ptr xs => simp [summarize]; split <;> simp

theorem hidden (ok : Valid p i v) (why : Failure) (m) :
    check p i m = some (view m (.failure why)) ↔
    ∃ e, (provider i.request ((i.host v).world i.request)).result = .error e ∧
      collapse e = why := by
  rw [emitted ok,Option.some.injEq,exact_view,failure i v]

theorem reveal (ok : Valid p i v) (m ys charge) :
    check p i m = some ⟨.ok ys charge,[]⟩ ↔
    ∃ xs, CanDeliver i.fs i.config i.request i.arena i.budget i.evidence v xs ∧
      xs.length < i.budget ∧ ys = header xs ∧ charge = xs.length+1 := by
  rw [emitted ok,Option.some.injEq]
  constructor
  · intro eq
    have ret : render (i.signal v) = .ok ys charge := congrArg View.output eq
    cases sig : i.signal v with
    | failure | exhausted => rw [sig] at ret; cases ret
    | returned line n =>
      obtain ⟨xs,data,paid,rfl,rfl⟩ := (success ok ..).mp sig
      rw [sig] at ret
      cases ret; exact ⟨xs,data,paid,rfl,rfl⟩
  · rintro ⟨xs,data,paid,rfl,rfl⟩
    rw [(success ok _ _).mpr ⟨xs,data,paid,rfl,rfl⟩]
    cases m <;> rfl

theorem no_expansion (ok : Valid p i v) (x y : Mode) :
    (check p i x).map View.output = (check p i y).map View.output := by
  rw [emitted ok,emitted ok]; rfl

theorem mismatch (diff : p ≠ canonical) (i m) : check p i m = none := by
  cases rep : check p i m with
  | none => rfl
  | some out =>
    obtain ⟨v,ok,_⟩ := checked.mp rep
    exact False.elim (diff (exact.mp ok.pass))

theorem refused (no : i.request.category = false) (p m) : check p i m = none := by
  cases rep : check p i m with
  | none => rfl
  | some out =>
    obtain ⟨v,ok,_⟩ := checked.mp rep
    exact False.elim (Bool.false_ne_true (no.symm.trans ok.category))

theorem stopped (no : ¬ ReadStartup.Ready i.config i.request) (p m) : check p i m = none := by
  cases rep : check p i m with
  | none => rfl
  | some out =>
    obtain ⟨v,ok,_⟩ := checked.mp rep
    exact False.elim (no ok.ready)

end ReadDisclosure
