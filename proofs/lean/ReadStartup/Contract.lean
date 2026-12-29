import ReadStartup.Check
import ReadRuntime.Cases

namespace ReadStartup
open CsvRead ReadRuntime

variable {s : Subject} {c : Config} {r : Request} {h : Host} {b : Nat}

theorem prerequisites {hist obs out}
    (ran : launch s c r h b = some (.guest (.ran hist obs out))) :
    s = canonical ∧ r.category = true ∧ b < 18446744073709551616 ∧ Ready c r := by
  by_cases ok : s = canonical
  · have pass := exact.mpr ok
    cases cat : r.category
    · rw [refused pass cat] at ran; cases ran
    by_cases budget : b < 18446744073709551616
    · cases eq : (startup c r).failed with
      | none => exact ⟨ok,rfl,budget,(iff_ready c r).mp eq⟩
      | some g => rw [(stopped pass cat budget eq h).1] at ran; cases ran
    · rw [invalid pass cat (Nat.le_of_not_lt budget)] at ran; cases ran
  · rw [mismatch ok] at ran; cases ran

theorem result (stable : Stable ((connected h c.writes r).world r) r) (ys) :
    (∃ hist obs, launch s c r h b = some (.guest (.ran hist obs (.ok ys)))) ↔
      s = canonical ∧ Ready c r ∧ b < 18446744073709551616 ∧
      ∃ xs, Delivered r ((connected h c.writes r).world r) xs ∧
        xs.length < b ∧ ys = header xs := by
  constructor
  · rintro ⟨hist,obs,eq⟩
    obtain ⟨ok,cat,budget,good⟩ := prerequisites eq
    rw [link (exact.mpr ok) cat budget good] at eq
    simp only [Option.map_eq_some_iff,Result.guest.injEq,exists_eq_right] at eq
    exact ⟨ok,good,budget,((answer_iff stable ys).mp ⟨hist,obs,eq⟩).2.2.2⟩
  · rintro ⟨ok,good,budget,xs,origin,paid,correct⟩
    have pos := (placed (r:=r) (w:=c.writes) h good.2.2.2.2.2.2.2.2.1).2
    have check : s.previous.reader = reference := by rw [ok]; rfl
    obtain ⟨hist,obs,eq⟩ := (answer_iff stable ys).mpr
      ⟨check,pos,budget,xs,origin,paid,correct⟩
    exact ⟨hist,obs,by rw [link (exact.mpr ok) origin.category budget good,eq]; rfl⟩

theorem service (pass : accepts s = true) (good : Ready c r)
    (budget : b < 18446744073709551616)
    (stable : Stable ((connected h c.writes r).world r) r)
    {xs} (delivered : Delivered r ((connected h c.writes r).world r) xs) :
    launch s c r h b = some (.guest (.ran (path (connected h c.writes r) r).exit.history
      ⟨if xs.length < b then .result (packed r.bump (header xs).length) else .exhausted,
        min (xs.length+1) b,(remember r.bump (xs.take b)).reverse⟩
      (if xs.length < b then .ok (header xs) else .fuel))) := by
  have pos := (placed (r:=r) (w:=c.writes) h good.2.2.2.2.2.2.2.2.1).2
  have ok : ReadRuntime.check s.previous.reader = true := by
    rw [exact.mp pass]; exact ReadRuntime.exact.mpr rfl
  rw [link pass delivered.category budget good,consistent ok pos budget,
    required pos stable delivered b]
  rfl

theorem possible (pass : accepts s = true) :
    (∃ hist obs, launch s {} Sample.request Cases.basic 7 =
      some (.guest (.ran hist obs (.ok [97,44,98])))) ∧
    (∃ hist obs, launch s {} Sample.request Cases.basic 6 =
      some (.guest (.ran hist obs .fuel))) := by
  have good : Ready {} Sample.request := (iff_ready _ _).mp (by decide +kernel)
  have done : Delivered Sample.request ((connected Cases.basic {} Sample.request).world
      Sample.request) Sample.payload := Cases.delivery
  have stable : Stable ((connected Cases.basic {} Sample.request).world Sample.request)
      Sample.request := Sample.stable
  exact ⟨⟨_,_,service pass good (by decide : 7 < _) stable done⟩,
    ⟨_,_,service pass good (by decide : 6 < _) stable done⟩⟩

end ReadStartup
