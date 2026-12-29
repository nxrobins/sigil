import HostEffects.Read

namespace HostEffects
open StreamLine

theorem header_through (xs : Bytes) :
    CsvRead.header (through xs) = CsvRead.header xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold CsvRead.header at *
    by_cases h : x = 10
    · simp [through,h]
    · simp [through,h,List.takeWhile_cons,ih]

theorem monotone {xs ys : Bytes} (sub : xs <+: ys) : through xs <+: through ys := by
  obtain ⟨rest,rfl⟩ := sub
  by_cases h : 10 ∈ xs
  · rw [through_found h]
    exact List.prefix_rfl
  · have no : through xs = xs := by simpa [through] using through_clear h []
    rw [through_clear h,no]
    exact List.prefix_append ..

/-- For supplied, possibly interrupted histories require a common source.
    The bytes read can stop early, but the provider cannot signal EOF
    before exhausting that source. A short positive read is insufficient. -/
structure From (xs : Bytes) (es : List Event) : Prop where
  part : (view es).received <+: xs
  endRead : 10 ∉ (view es).received → EndRead (view es) → (view es).received = xs

variable {b : Bundle} {p : Policy} {xs ys : Bytes} {es : List Event}

theorem through_source {i engine}
    (h : acceptsOutput i engine p es ys = true) (origin : From xs es) :
    ys = through xs := by
  obtain ⟨_,_,_,exactBytes,eof⟩ := accepted_output h
  rw [exactBytes]
  by_cases has : 10 ∈ (view es).received
  · obtain ⟨tail,eq⟩ := origin.part
    rw [← eq,through_found has]
  · have absent : 10 ∉ ys := by rw [exactBytes,through_lf]; exact has
    rw [origin.endRead has (eof absent)]

theorem through_cut {i engine s} (h : execute i engine p es = some s)
    (part : (view es).received <+: xs) {a} (cut : a <+: es) :
    SoundPrefix p a ∧ (view a).written <+: through xs := by
  obtain ⟨ok,tr⟩ := checked_replay.mp h
  obtain ⟨tail,eq⟩ := cut
  have history := (guarantee ok).history _ _ _ _ h
  have pref := history.cuts _ ⟨tail,eq⟩
  have keep := (history.keeps a tail eq.symm).1
  exact ⟨pref,pref.2.trans (monotone (keep.trans part))⟩

/-- One history is enough for both layouts and both modeled engines.
    Every grant, ticket, transfer and reply is still checked. -/
structure Shared (b : Bundle) (p : Policy) (schedule : Schedule) (fuel : Nat)
    (xs : Bytes) (es : List Event) : Prop where
  engines : ∀ l engine, emit (b.line l) engine p schedule fuel xs = some es ∧
    acceptsOutput (b.line l) engine p es (through xs) = true
  origin : From xs es
  header : CsvRead.header (view es).written = CsvRead.header xs
  written : (view es).written = through xs
  cuts : ∀ a, a <+: es → SoundPrefix p a ∧ (view a).written <+: through xs
  costs : requests es ≤ 2 * xs.length + 4 ∧ debits es ≤ 2 * xs.length + 1

theorem shared (ok : Valid b) (grant : Granted p) (schedule)
    {fuel} (enough : 2 * xs.length + 4 ≤ fuel) :
    ∃ es, Shared b p schedule fuel xs es := by
  let es := session p schedule fuel xs
  have all : ∀ l engine, emit (b.line l) engine p schedule fuel xs = some es ∧
      acceptsOutput (b.line l) engine p es (through xs) = true :=
    fun l e => ⟨emit_iff.mpr ⟨(ok.line l).2,grant,rfl⟩,
      (must_accept (ok.line l).2 grant schedule enough e).1⟩
  obtain ⟨generated,reported⟩ := all .normal .wasm
  obtain ⟨run,wrote⟩ := of_decide_eq_true reported
  have part : (view es).received <+: xs :=
    (must_accept (ok.line .normal).2 grant schedule enough .wasm).2.1
  have budgets := ((guarantee (ok.line .normal).2).bounded _ _ _ _ _ _ generated).2
  refine ⟨es,all,⟨part,?_⟩,by rw [wrote,header_through],wrote,
    fun _ cut => through_cut run part cut,budgets⟩
  intro noLF _
  have eq := (accepted_output reported).2.2.2.1
  have clear : 10 ∉ xs := by rw [← through_lf,eq,through_lf]; exact noLF
  have left : through xs = xs := by simpa [through] using through_clear clear []
  have right : through (view es).received = (view es).received := by
    simpa [through] using through_clear noLF []
  exact right.symm.trans (eq.symm.trans left)

end HostEffects
