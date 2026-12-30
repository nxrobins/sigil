import HttpWatch.Pool

namespace HttpWatch

def Op.id : Op → Nat
  | .add i _ | .compensate i | .failed i | .spawn i | .release i => i

theorem no_change {p q : Pool} {i : Nat} {a : Op}
    (h : p.step a = some q) (other : a.id ≠ i) : q.slots[i]? = p.slots[i]? := by
  cases a with
  | add k n =>
    simp [Pool.step] at h
    obtain ⟨⟨rfl,rfl,_⟩,rfl⟩ := h
    simp only [Op.id] at other
    by_cases small : i < p.slots.length
    · exact List.getElem?_append_left small
    · rw [List.getElem?_eq_none (by simp; omega),List.getElem?_eq_none (by omega)]
  | _ =>
    simp only [Pool.step,Pool.shift,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at h
    obtain ⟨ys,test,rfl⟩ := h
    exact (updated test).2.2.2 _ other

theorem lifecycle {p q : Pool} {i : Nat} {a : Op}
    (h : p.step a = some q) (mine : a.id = i) :
    match a with
    | .add _ n => p.slots[i]? = none ∧ p.count = n ∧ q.count = n+1 ∧
        q.slots[i]? = some (if n < 64 then .reserved else .rejected)
    | .spawn _ => p.slots[i]? = some .reserved ∧ q.slots[i]? = some .live ∧ q.count = p.count
    | .failed _ => p.slots[i]? = some .reserved ∧ q.slots[i]? = some .spent ∧ q.count = p.count-1
    | .compensate _ => p.slots[i]? = some .rejected ∧ q.slots[i]? = some .spent ∧ q.count = p.count-1
    | .release _ => p.slots[i]? = some .live ∧ q.slots[i]? = some .spent ∧ q.count = p.count-1 := by
  subst i
  cases a with
  | add i n =>
    simp [Pool.step] at h
    obtain ⟨⟨rfl,rfl,_⟩,rfl⟩ := h
    simp [Op.id]
  | _ =>
    simp only [Pool.step,Pool.shift,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at h
    obtain ⟨ys,test,rfl⟩ := h
    exact ⟨(updated test).1,(updated test).2.1,rfl⟩

theorem retired {i p q ops} (done : (p : Pool).slots[i]? = some .spent)
    (ok : replayPool p ops = some q) :
    q.slots[i]? = some .spent ∧ ∀ op ∈ ops, Op.id op ≠ i := by
  induction ops generalizing p with
  | nil => cases ok; exact ⟨done, by simp⟩
  | cons a xs ih =>
    obtain ⟨u,h,k⟩ := Option.bind_eq_some_iff.mp ok
    have other : a.id ≠ i := by
      intro same
      have law := lifecycle h same
      cases a <;> simp [done] at law
    obtain ⟨v,w⟩ := ih ((no_change h other).trans done) k
    exact ⟨v,by simp only [List.forall_mem_cons];exact ⟨other,w⟩⟩

theorem initial_segment {xs ys p q} (ok : replayPool p (xs ++ ys) = some q) :
    ∃ mid, replayPool p xs = some mid ∧ replayPool mid ys = some q := by
  induction xs generalizing p with
  | nil => exact ⟨p,rfl,ok⟩
  | cons a xs ih =>
    obtain ⟨u,h,k⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨mid,l,r⟩ := ih k
    exact ⟨mid,Option.bind_eq_some_iff.mpr ⟨u,h,l⟩,r⟩

theorem all_prefixes {xs ys q} (ok : replayPool {} ys = some q) (part : xs <+: ys) :
    ∃ p, replayPool {} xs = some p ∧ p.Safe := by
  obtain ⟨more,rfl⟩ := part
  obtain ⟨p,h,_⟩ := initial_segment ok
  exact ⟨p,h,reachable h⟩

end HttpWatch
