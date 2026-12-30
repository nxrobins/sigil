import FileWrite.Handle

namespace FileWrite

variable {body done : Bytes} {s t : State} {o : Object} {e : Event} {es : List Event}

theorem one (h : Account body done s) (took : step o s e = some t) :
    Account body (done ++ writes [e]) t := by
  cases s <;> cases e <;> simp only [step] at took <;> try contradiction
  · split at took <;> try contradiction
    cases took
    simpa [writes, Account] using h
  · rename_i xs id ys
    split at took <;> try contradiction
    rename_i valid
    cases took
    obtain ⟨_,_,hp⟩ := valid
    obtain ⟨_,eq⟩ := h
    have h1 := initial (done ++ ys) (xs.drop ys.length)
    rw [List.append_assoc, suffix_after_commit hp, eq] at h1
    simpa [writes] using h1
  · cases took
    simpa [writes, Account] using h
  · cases took
    simpa [writes, Account] using shorter h.2 h.1
  · cases took
    simpa [writes, Account] using shorter h.2 h.1
  · split at took <;> try contradiction
    cases took
    simpa [writes, Account] using h
  · split at took <;> try contradiction
    cases took
    simpa [writes, Account] using h

theorem many (h : Account body done s) (took : run o s es = some t) :
    Account body (done ++ writes es) t := by
  induction es generalizing s done with
  | nil =>
    cases took
    simpa [writes] using h
  | cons e es ih =>
    rw [run, Option.bind_eq_some_iff] at took
    obtain ⟨u,a,b⟩ := took
    have k := ih (one h a) b
    rw [List.append_assoc, ← writes_append] at k
    exact k

theorem accounted (h : run o (next body) es = some t) : Account body (writes es) t := by
  simpa using many (show Account body [] (next body) from initial [] body) h

theorem retained (h : Account body done s) : done <+: body := by
  cases s <;> simp only [Account] at h
  · exact ⟨_,h.2⟩
  · exact ⟨_,h.2⟩
  all_goals
    split at h
    · exact h ▸ List.prefix_refl _
    · exact h.1

theorem cut {a} (h : run o (next body) es = some t) (part : a <+: es) :
    ∃ u, run o (next body) a = some u ∧ Account body (writes a) u ∧
      writes a <+: writes es ∧ writes es <+: body := by
  have all := retained (accounted h)
  obtain ⟨b,rfl⟩ := part
  rw [run_append, Option.bind_eq_some_iff] at h
  obtain ⟨u,hu,_⟩ := h
  exact ⟨u,hu,accounted hu,⟨writes b,(writes_append ..).symm⟩,all⟩

theorem success (h : run o (next body) es = some (.stopped .ok)) : writes es = body := by
  simpa [Account] using accounted h

theorem failure {k} (h : run o (next body) es = some (.stopped k)) (e : k ≠ .ok) :
    writes es <+: body ∧ writes es ≠ body := by
  simpa [Account,e] using accounted h

theorem awaiting (xs) (h : run o (next body) es = some (.pending xs)) :
    xs ≠ [] ∧ writes es ++ xs = body := accounted h

theorem in_order {a b} (h : run o (next body) (a ++ e :: b) = some t) :
    ∃ u v, run o (next body) a = some u ∧ Account body (writes a) u ∧
      step o u e = some v ∧ run o v b = some t := by
  rw [run_append, Option.bind_eq_some_iff] at h
  obtain ⟨u,ha,hb⟩ := h
  rw [run, Option.bind_eq_some_iff] at hb
  obtain ⟨v,hv,rest⟩ := hb
  exact ⟨u,v,ha,accounted ha,hv,rest⟩

end FileWrite
