import KvIdentity.Media

namespace KvIdentity
open KeyValue

structure Exclusive (d : Disk) : Prop where
  bound : ∀ a x, d.files a = some x → x.id < d.next
  unique : ∀ a b x y, d.files a = some x → d.files b = some y → x.id = y.id → a = b

variable {d : Disk}

theorem issued (ok : Exclusive d) {k} (h : d.next ≤ k) :
    Exclusive {d with next := k} :=
  ⟨fun a x eq => Nat.lt_of_lt_of_le (ok.bound a x eq) h,ok.unique⟩

theorem assign_exclusive (ok : Exclusive d) (a : Address) (x : Option File)
    (safe : ∀ f, x = some f → f.id < d.next ∧
      ∀ b g, d.files b = some g → f.id = g.id → a = b) :
    Exclusive (assign d a x) := by
  constructor
  · intro b f hit
    simp only [assign] at hit ⊢
    split at hit
    · exact (safe _ hit).1
    · exact ok.bound _ _ hit
  · intro b c f g l r eq
    simp only [assign] at l r
    split at l <;> split at r
    · rename_i p q; exact p.trans q.symm
    · rename_i p _; exact p.trans ((safe _ l).2 _ _ r eq)
    · rename_i q; exact ((safe _ r).2 _ _ l eq.symm).symm.trans q.symm
    · exact ok.unique _ _ _ _ l r eq

theorem erase_one (ok : Exclusive d) (a) : Exclusive (assign d a none) :=
  assign_exclusive ok a none (by simp)

theorem allocate (ok : Exclusive d) (a f) : Exclusive (writing d a f) := by
  cases hit : d.files a with
  | none =>
    rw [writing,hit]
    apply assign_exclusive (issued ok (Nat.le_succ _))
    intro y eqy; cases eqy
    refine ⟨Nat.lt_succ_self _,?_⟩
    intro b g found eq
    exact ((Nat.ne_of_lt (ok.bound _ _ found)) eq.symm).elim
  | some x =>
    rw [writing,hit]
    apply assign_exclusive ok
    intro y eqy; cases eqy
    exact ⟨ok.bound a x hit,fun b g found eq => ok.unique a b x g hit found eq⟩

theorem move (ok : Exclusive d) (s) : Exclusive (publishAt d s) := by
  apply assign_exclusive (erase_one ok _)
  intro f taken
  refine ⟨ok.bound _ _ taken,?_⟩
  intro b g found same
  simp only [assign] at found
  split at found
  · contradiction
  · rename_i different
    exact (different (ok.unique _ _ _ _ found taken same.symm)).elim

theorem still (ok : Exclusive d) (s a) : Exclusive (changeAt d s a) := by
  cases a with
  | handle e =>
    cases e <;> simp only [changeAt] <;> first | exact ok | apply allocate ok
  | _ => simp only [changeAt]; first | exact ok | apply allocate ok | apply move ok | apply erase_one ok

theorem lifetimes (ok : Exclusive d) (j : Journal) : Exclusive (applyLog d j) := by
  induction j generalizing d with
  | nil => exact ok
  | cons x xs ih =>
    change Exclusive (applyLog (step d x) xs)
    apply ih
    cases x <;> first | exact ok | exact still ok _ _

theorem no_alias (ok : Exclusive d) (j : Journal) {s t r u x y}
    (left : (applyLog d j).files (site s r) = some x)
    (right : (applyLog d j).files (site t u) = some y)
    (eq : x.id = y.id) : s = t ∧ r = u :=
  site_eq.mp ((lifetimes ok j).unique _ _ _ _ left right eq)

end KvIdentity
