import ReadProvider.Check
import ReadRuntime.Cases

namespace ReadProvider
open CsvRead ReadRuntime
open ReadStartup (Subject Config)

variable {s : Subject} {c : Config} {f : Installation} {r : Request} {b : Nat}
    {e : Evidence} {v : Reply} {a : Arena} {xs : Bytes}

/-- The previous abstract Stable premise is derived for this provider. -/
theorem agreement (pass : ReadStartup.accepts s = true) (roots : rootsOK r = true)
    (cat : r.category = true) (budget : b < 18446744073709551616)
    (ready : ReadStartup.Ready c r) (seen : observe f c r b e = some v) (a) :
    assess s f c r a b e =
      (invoke .csv r ((v.host (pageState c r a)).world r)
        (ReadStartup.prepared c.writes r).memory b).map ReadStartup.Result.guest := by
  rw [consistent pass roots seen]
  exact ReadStartup.agreement pass cat budget ready (stable seen (pageState c r a))

theorem requirements (ok : CanDeliver f c r a b e v xs) :
    r.category = true ∧ b < 18446744073709551616 ∧ ReadStartup.Ready c r := by
  obtain ⟨_,_,_,_,_,_,query,_⟩ := ok
  obtain ⟨cat,le,ready,_⟩ := asked.mp query
  exact ⟨cat,le,ready⟩

theorem service (pass : ReadStartup.accepts s = true) (roots : rootsOK r = true)
    (seen : observe f c r b e = some v) (ok : CanDeliver f c r a b e v xs) :
    assess s f c r a b e = some (.guest (.ran
      (path (v.host (pageState c r a)) r).exit.history
      ⟨if xs.length < b then .result (packed r.bump (header xs).length) else .exhausted,
        min (xs.length+1) b,(remember r.bump (xs.take b)).reverse⟩
      (if xs.length < b then .ok (header xs) else .fuel))) := by
  obtain ⟨_,budget,ready⟩ := requirements ok
  rw [consistent pass roots seen]
  exact ReadStartup.service (h:=v.host a) pass ready budget
    (stable seen (pageState c r a)) ((delivery seen).mpr ok)

theorem result (ys) :
    (∃ hist obs, assess s f c r a b e = some (.guest (.ran hist obs (.ok ys)))) ↔
    s = ReadStartup.canonical ∧ rootsOK r = true ∧
      ∃ v xs, observe f c r b e = some v ∧ CanDeliver f c r a b e v xs ∧
        xs.length < b ∧ ys = header xs := by
  constructor
  · rintro ⟨hist,obs,eq⟩
    obtain ⟨pass,roots,v,seen,launched⟩ := checked.mp eq
    have same := ReadStartup.result (s:=s) (h:=v.host a) (b:=b) (c:=c) (r:=r)
      (stable seen (pageState c r a)) ys
    obtain ⟨_,_,_,xs,done,paid,exact⟩ := same.mp ⟨hist,obs,launched⟩
    exact ⟨pass,roots,v,xs,seen,(delivery seen).mp done,paid,exact⟩
  · rintro ⟨pass,roots,v,xs,seen,ok,paid,rfl⟩
    have eq := service (ReadStartup.exact.mpr pass) roots seen ok
    rw [if_pos paid,if_pos paid] at eq
    exact ⟨_,_,eq⟩

theorem canonical_roots {out} (eq : assess s f c r a b e = some out)
    (admitted : r.category = true) :
    ∀ root ∈ r.roots, parse (absolute root) = some root := by
  have valid := (checked.mp eq).2.1
  simp [rootsOK,admitted] at valid
  exact fun root mem => render (valid root mem)

end ReadProvider
