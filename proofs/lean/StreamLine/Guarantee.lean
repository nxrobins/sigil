import StreamLine.Fuel

namespace StreamLine

/-- Every finite observation, including those of an unfinished session.
    Future activity after cancellation can only settle the outstanding call. -/
structure History (p : Policy) (es : List Event) (s : State) : Prop where
  cuts : ∀ a, a <+: es → SoundPrefix p a
  keeps : ∀ a b, es = a ++ b → (view a).received <+: (view es).received ∧
    (view a).written <+: (view es).written
  cancellation : ∀ a b, es = a ++ .cancel :: b →
    Cancelling s ∧ ∀ e ∈ b, Settlement e
  success : s = .stop .ok → Success es
  fault : ∀ n, s = .stop (.failed n) → ∃ a, es = a ++ [.reply n false]

/-- Safety is independent of the successful provider schedule.
    Only the constructive completion clause assumes that service. -/
structure Guarantee (i : Image) : Prop where
  history : ∀ engine p es s, execute i engine p es = some s → History p es s
  denied : ∀ engine p, ¬Granted p →
    execute i engine p [] = some (.stop .denied) ∧
    ∀ e es, execute i engine p (e :: es) = none
  reported : ∀ engine p es ys, acceptsOutput i engine p es ys = true →
    ys = (view es).written ∧ ys = through (view es).received ∧
      (10 ∉ ys → EndRead (view es))
  bounded : ∀ engine p schedule fuel source es,
    emit i engine p schedule fuel source = some es →
    (∃ s, execute i engine p es = some s) ∧
    requests es ≤ 2 * source.length + 4 ∧ debits es ≤ 2 * source.length + 1
  completes : ∀ engine p schedule fuel source, Granted p →
    2 * source.length + 4 ≤ fuel →
    ∃ es, emit i engine p schedule fuel source = some es ∧
      acceptsOutput i engine p es (through source) = true ∧ (view es).received <+: source

theorem guarantee {i : Image} (h : checked i = true) : Guarantee i where
  history _ _ _ _ run := by
    obtain ⟨_,tr⟩ := checked_replay.mp run
    refine ⟨fun _ => every_cut tr,?_,?_,?_,?_⟩
    · rintro a b rfl; exact retained a b
    · rintro a b rfl; exact no_restart tr
    · rintro rfl; exact success tr
    · rintro n rfl; exact failed tr
  denied engine p no := by
    simp only [correspondence h]
    exact no_grants no
  reported _ _ _ _ run :=
    ⟨(of_decide_eq_true run).2.symm,(accepted_output run).2.2.2⟩
  bounded _ _ _ _ _ _ run := by
    have data := budget_cut run
    have paid := total_fuel run
    obtain ⟨_,grant,rfl⟩ := emit_iff.mp run
    exact ⟨data.1,request_bound grant ..,paid.1⟩
  completes engine p schedule fuel source grant enough := by
    obtain ⟨es,generated,answer,part,_⟩ := emission h grant enough engine schedule
    exact ⟨es,generated,answer,part⟩

theorem sound {i : Image} : checked i = true ↔ Guarantee i :=
  ⟨guarantee,fun ok => by
    have a : Granted ⟨3,8,some 3,some 8,2⟩ := by decide +kernel
    obtain ⟨es,run,_,_⟩ := ok.completes .wasm _ (fun _ => {}) 6 [10] a (by decide)
    exact (emit_iff.mp run).1⟩

end StreamLine
