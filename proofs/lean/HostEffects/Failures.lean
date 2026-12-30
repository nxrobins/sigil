import HostEffects.Boundary

namespace HostEffects
open CsvRead

/-- The observable code does not determine how far the transaction ran. -/
structure Failures (b : Bundle) (r : Request) (w : World) (mem : Memory)
    (fuel : Nat) : Prop where
  long : pathLimit < r.input.length → replay b.csv r w mem fuel = some (.ran
      (finish [.call r.input] (.error .longPath)) ⟨.result (-413),0,[]⟩ (.hostError 413))
  malformed : r.input.length ≤ pathLimit → r.text = none →
    replay b.csv r w mem fuel = some (.ran
      (finish [.call r.input] (.error .malformed)) ⟨.result (-400),0,[]⟩ (.hostError 400))
  missing : ∀ s, r.input.length ≤ pathLimit → r.text = some s → w.lookup s = none →
    replay b.csv r w mem fuel = some (.ran
      (finish [.call r.input,.canonicalize s,.resolved none] (.error .unresolved))
      ⟨.result (-404),0,[]⟩ (.hostError 404))
  denied : ∀ s o, r.input.length ≤ pathLimit → r.text = some s → w.lookup s = some o →
    r.allows o.path = false → replay b.csv r w mem fuel = some (.ran
      (finish (prelude r s o false) (.error .forbidden))
      ⟨.result (-403),0,[]⟩ (.hostError 403))
  unopened : ∀ s o, Allowed r w s o → w.fetch o.path = .unopened →
    replay b.csv r w mem fuel = some (.ran
      (finish (answer r s o .unopened) (.error .io)) ⟨.result (-404),0,[]⟩ (.hostError 404))
  interrupted : ∀ s o xs, Allowed r w s o → w.fetch o.path = .interrupted o xs →
    replay b.csv r w mem fuel = some (.ran
      (finish (answer r s o (.interrupted o xs)) (.error .io))
      ⟨.result (-404),0,[]⟩ (.hostError 404))
  large : ∀ s o xs, Allowed r w s o → w.fetch o.path = .complete o xs →
    fileLimit < xs.length → replay b.csv r w mem fuel = some (.ran
      (finish (answer r s o (.complete o xs)) (.error .tooLarge))
      ⟨.result (-413),0,[]⟩ (.hostError 413))
  reserve : ∀ s o xs, Allowed r w s o → w.fetch o.path = .complete o xs →
    xs.length ≤ fileLimit → w.store = .unavailable →
    replay b.csv r w mem fuel = some (.ran
      (finish (answer r s o (.complete o xs)) (.error .reserve))
      ⟨.result (-500),0,[]⟩ (.hostError 500))
  copy : ∀ s o xs, Allowed r w s o → w.fetch o.path = .complete o xs →
    xs.length ≤ fileLimit → w.store = .afterBump →
    replay b.csv r w mem fuel = some (.ran
      (finish (answer r s o (.complete o xs) ++ [.bump r.bump (r.bump + xs.length)])
        (.error .copy))
      ⟨.result (-500),0,[]⟩ (.hostError 500))
  exhausted : ∀ s o xs, Allowed r w s o → w.fetch o.path = .complete o xs →
    xs.length ≤ fileLimit → w.store = .written → fuel ≤ xs.length →
    replay b.csv r w mem fuel = some (.ran
      (finish (answer r s o (.complete o xs) ++
        [.bump r.bump (r.bump + xs.length),.write r.bump xs]) (.data r.bump xs))
      ⟨.exhausted,fuel,(remember r.bump (xs.take fuel)).reverse⟩ .fuel)

theorem failures {b r mem fuel} (ok : Valid b) (placed : Placed r mem fuel)
    (cat : r.category = true) (w) : Failures b r w mem fuel := by
  have replayed := CsvRead.exact (w:=w) (only_original.mp ok.csv) placed.path
    placed.space placed.word
  constructor <;> rw [replayed]
  · exact fun lim => host_error .csv mem fuel (exact_history.mpr ⟨cat,.long lim⟩)
      (e := .longPath) rfl
  · exact fun lim txt => host_error .csv mem fuel (exact_history.mpr ⟨cat,.bad lim txt⟩)
      (e := .malformed) rfl
  · exact fun _ lim txt look => missing cat lim txt look mem fuel
  · exact fun _ _ lim txt look no => denied cat lim txt look no mem fuel
  · exact fun _ _ allow tx => host_error .csv mem fuel
      (exact_history.mpr ⟨cat,.reading allow (.unopened tx)⟩) (e := .io) rfl
  · exact fun _ _ _ allow part => interrupted cat allow part mem fuel
  · exact fun _ _ _ allow tx big => host_error .csv mem fuel
      (exact_history.mpr ⟨cat,.reading allow (.large tx big)⟩) (e := .tooLarge) rfl
  · exact fun _ _ _ allow tx size fail => host_error .csv mem fuel
      (exact_history.mpr ⟨cat,.reading allow (.reserve tx size fail)⟩) (e := .reserve) rfl
  · exact fun _ _ _ allow tx size fail => failed_copy cat allow tx size fail mem fuel
  · exact fun _ _ _ allow tx size store low => unpaid cat allow tx size store mem fuel low

end HostEffects
