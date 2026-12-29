import ReadDisclosure.Link

namespace ReadDisclosure
open CsvRead ReadRuntime ReadProvider

variable {p : Program} {i j : Input} {v w : Reply} {m : Mode} {out : View}

theorem Valid.stability (ok : Valid p i v) :
    Stable ((i.host v).world i.request) i.request := stable ok.seen _

theorem Valid.guarantees (ok : Valid p i v) (m cut)
    (early : cut <+: (i.exit v).journal) :
    Safe i.request ((i.host v).world i.request) (visible cut) ∧
    listen m (hooks cut) <+: (view m (i.signal v)).events ∧
    ((¬∃ name wire op, i.evidence = .resolved name wire (some op)) →
      ∀ e ∈ cut, harmless e = true) :=
  ⟨safe ok.category ok.stability early,prefix_events m _ _ _ _ early,
    fun no => only_mediation ok.seen no _ cut early⟩

theorem entered {h o y} (pass : accepts p = true)
    (seen : observe i.fs i.config i.request i.budget i.evidence = some v)
    (ran : i.run p = some (.guest (.ran h o y))) : Valid p i v := by
  obtain ⟨yes,roots,t,actual,launch⟩ := ReadProvider.checked.mp ran
  have guest := ReadStartup.exact.mpr yes
  have cat : i.request.category = true := by
    cases c : i.request.category
    · rw [ReadStartup.refused guest c] at launch; cases launch
    · rfl
  have limit : i.budget < 18446744073709551616 := by
    apply Classical.byContradiction; intro no
    rw [ReadStartup.invalid guest cat (Nat.le_of_not_lt no)] at launch; contradiction
  have ready : ReadStartup.Ready i.config i.request := by
    rw [← ReadStartup.iff_ready]
    cases eq : (ReadStartup.startup i.config i.request).failed
    · rfl
    · rw [(ReadStartup.stopped guest cat limit eq _).1] at launch; cases launch
  exact ⟨pass,roots,cat,limit,ready,seen⟩

theorem checked : check p i m = some out ↔
    ∃ v, Valid p i v ∧ out = view m (i.signal v) := by
  constructor
  · intro ret
    have orig := ret
    unfold check at ret
    by_cases pass : accepts p = true
    · cases seen : observe i.fs i.config i.request i.budget i.evidence with
      | none => simp [guard,pass,seen] at ret
      | some v =>
        cases ran : i.run p with
        | none => simp [guard,pass,seen,ran] at ret
        | some res =>
          cases res with
          | stopped => simp [guard,pass,seen,ran] at ret
          | guest report =>
            cases report with
            | refused => simp [guard,pass,seen,ran] at ret
            | ran h o y =>
              have ok := entered pass seen ran
              exact ⟨v,ok,Option.some.inj (orig.symm.trans (emitted ok m))⟩
    · simp [guard,pass] at ret; cases ret
  · rintro ⟨v,ok,rfl⟩; exact emitted ok _

theorem comparison (left : Valid p i v) (right : Valid p j w) (m) :
    check p i m = check p j m ↔ i.signal v = j.signal w := by
  rw [emitted left,emitted right,Option.some.injEq,exact_view]

theorem data_iff (ok : Valid p i v) (xs) :
    (∃ ptr, (i.exit v).result = .data ptr xs) ↔
      CanDeliver i.fs i.config i.request i.arena i.budget i.evidence v xs := by
  rw [← delivery ok.seen]
  constructor
  · rintro ⟨ptr,res⟩
    exact ((delivered ok.stability).mp ⟨_,ok.med,res⟩).2
  · intro can
    obtain ⟨h,med,out⟩ := (delivered ok.stability).mpr ⟨rfl,can⟩
    rw [ok.med] at med; cases med
    exact ⟨_,out⟩

theorem success (ok : Valid p i v) (ys n) :
    i.signal v = .returned ys n ↔
    ∃ xs, CanDeliver i.fs i.config i.request i.arena i.budget i.evidence v xs ∧
      xs.length < i.budget ∧ ys = header xs ∧ n = xs.length := by
  simp only [← data_iff ok,Input.signal,summarize]
  cases (i.exit v).result with
  | error e => simp
  | data ptr xs => by_cases funds : xs.length < i.budget <;> simp [funds,eq_comm]

theorem same_delivery (left : Valid p i v) (right : Valid p j w)
    {xs ys}
    (a : CanDeliver i.fs i.config i.request i.arena i.budget i.evidence v xs)
    (b : CanDeliver j.fs j.config j.request j.arena j.budget j.evidence w ys)
    (le : xs.length < i.budget) (lt : ys.length < j.budget) (m) :
    check p i m = check p j m ↔ header xs = header ys ∧ xs.length = ys.length := by
  rw [comparison left right,(success left _ _).mpr ⟨xs,a,le,rfl,rfl⟩,
    (success right _ _).mpr ⟨ys,b,lt,rfl,rfl⟩,Signal.returned.injEq]

end ReadDisclosure
