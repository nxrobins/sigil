import FileWrite.Service

namespace FileWrite


theorem ending (o k es t) (h : run o (.closing k) es = some t) :
    es <+: (finish o k).events := by
  cases es with
  | nil => exact List.nil_prefix
  | cons e es =>
    rw [run, Option.bind_eq_some_iff] at h
    obtain ⟨u,h1,h2⟩ := h
    cases e <;> simp only [step] at h1 <;> try contradiction
    split at h1 <;> try contradiction
    rename_i eq
    subst_vars
    cases h1
    cases es with
    | nil => exact ⟨[.reply k.code],rfl⟩
    | cons e es =>
      rw [run, Option.bind_eq_some_iff] at h2
      obtain ⟨v,h3,h4⟩ := h2
      cases e <;> simp only [step] at h3 <;> try contradiction
      split at h3 <;> try contradiction
      rename_i eq
      subst_vars
      cases h3
      cases es with
      | nil => exact List.prefix_refl _
      | cons e es => rw [stopped] at h4; contradiction

/-- Every accepted cut has at least one finite completion. This does not
    require that the real service eventually provide such a completion. -/
theorem realize (o : Object) (xs : Bytes) (es : List Event) (t : State)
    (h : run o (next xs) es = some t) :
    ∃ ts, es <+: (serve o xs ts).events := by
  by_cases ne : xs = []
  · subst xs
    exact ⟨[],ending o .ok es t h⟩
  cases es with
  | nil => exact ⟨[],List.nil_prefix⟩
  | cons e es =>
    rw [next,if_neg ne,run, Option.bind_eq_some_iff] at h
    obtain ⟨u,h1,h2⟩ := h
    cases e <;> simp only [step] at h1 <;> try contradiction
    split at h1 <;> try contradiction
    rename_i valid
    rcases valid with ⟨rfl,rfl,_⟩
    cases h1
    cases es with
    | nil =>
      refine ⟨[],?_⟩
      rw [serve.eq_def]; dsimp only; rw [if_neg ne]
      exact ⟨_,rfl⟩
    | cons e es =>
      rw [run, Option.bind_eq_some_iff] at h2
      obtain ⟨v,h3,h4⟩ := h2
      cases e <;> simp only [step] at h3 <;> try contradiction
      · rename_i id ys
        split at h3 <;> try contradiction
        rename_i valid
        rcases valid with ⟨rfl,pos,hp⟩
        cases h3
        obtain ⟨ts,tail,ok⟩ := realize _ _ _ _ h4
        refine ⟨.quota (ys.length-1) :: ts, tail, ?_⟩
        have len : ys.length - 1 + 1 = ys.length := by
          have : ys.length ≠ 0 := by simpa
          omega
        rw [serve.eq_def]; dsimp only; rw [if_neg ne]
        simp only [prepend,len,← (List.prefix_iff_eq_take.mp hp),List.cons_append,ok]
      · cases h3
        rw [← show next _ = _ from if_neg ne] at h4
        obtain ⟨ts,tail,ok⟩ := realize _ _ _ _ h4
        refine ⟨.interrupted :: ts, tail, ?_⟩
        rw [serve.eq_def]; dsimp only; rw [if_neg ne]
        simp [prepend,ok]
      · cases h3
        obtain ⟨tail,ok⟩ := ending _ _ _ _ h4
        refine ⟨[.zero],tail,?_⟩
        rw [serve.eq_def]; dsimp only; rw [if_neg ne]
        simp [prepend,ok]
      · cases h3
        obtain ⟨tail,ok⟩ := ending _ _ _ _ h4
        refine ⟨[.failed],tail,?_⟩
        rw [serve.eq_def]; dsimp only; rw [if_neg ne]
        simp [prepend,ok]
termination_by es.length

theorem possible (o xs es) :
    (∃ t, run o (next xs) es = some t) ↔ ∃ ts, es <+: (serve o xs ts).events := by
  constructor
  · rintro ⟨t,h⟩
    exact realize _ _ _ _ h
  · rintro ⟨ts,h⟩
    obtain ⟨t,checked,_⟩ := cut (conforms o xs ts) h
    exact ⟨t,checked⟩

theorem stopped_realizable (o xs es k) :
    run o (next xs) es = some (.stopped k) ↔
    ∃ ts, serve o xs ts = ⟨es,k⟩ := by
  constructor
  · intro h
    obtain ⟨ts,tail,eq⟩ := realize _ _ _ _ h
    have sat := conforms o xs ts
    unfold Checks at sat
    rw [← eq,run_append,h] at sat
    refine ⟨ts,?_⟩
    cases tail with
    | nil =>
      simp only [List.append_nil] at eq
      simp [run] at sat
      rw [eq,sat]
    | cons e es =>
      change run o (.stopped k) (e :: es) = _ at sat
      rw [stopped] at sat
      contradiction
  · rintro ⟨ts,h⟩
    have sat := conforms o xs ts
    rw [h] at sat
    exact sat

end FileWrite
