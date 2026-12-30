import StreamCursor.Decision

namespace StreamDisclosure.Unread
open StreamCursor StreamLine StreamController StreamBudget

/-- The only way input bytes can affect one instruction is through a
    committed read. In particular a refusal cannot test the unread suffix. -/
def ViaRead (p : Policy) (xs ys : Bytes) (a a' : Option Action) : Prop :=
  a = a' ∨ ∃ n k u ls, a = some (.commit n (.read p.input p.capacity) (xs.take k),u,ls) ∧
    xs.take k ≠ ys.take k

variable {p : Policy} {i : Image} {xs ys : Bytes} {e : Engine}

theorem send_read (v : checked i = true) (yes : gate p) (e xs ys n b flag q t) :
    ViaRead p xs ys (send (invoke i e) p xs n b flag q t)
      (send (invoke i e) p ys n b flag q t) := by
  cases t with
  | read =>
    by_cases same : xs.take (min q p.capacity) = ys.take (min q p.capacity)
    · left; simp only [send,same]
    right
    have size : (xs.take (min q p.capacity)).length ≤ 4096 :=
      Nat.le_trans (by simp;omega : (xs.take (min q p.capacity)).length ≤ p.capacity) yes.2.2.2.2.2.2
    refine ⟨n,min q p.capacity,?_⟩
    cases flag
    · simp only [send,Bool.false_eq_true,if_false,exact_guest v e size b]
      exact ⟨_,_,rfl,same⟩
    · exact ⟨_,_,rfl,same⟩
  | _ => exact Or.inl rfl

theorem dispatch_read (v : checked i = true) (e p xs ys r c) :
    ViaRead p xs ys (dispatch (invoke i e) p xs r c)
      (dispatch (invoke i e) p ys r c) := by
  rcases r with ⟨s,b⟩
  cases s with
  | exhausted => exact Or.inl rfl
  | normal phase =>
    cases phase with
    | pending n t f =>
      cases c with
      | transfer k q =>
        by_cases h : k = n ∧ q ≠ 0 ∧ gate p
        · simp only [dispatch,if_pos h]
          exact send_read v h.2.2 e xs ys n b f q t
        simp only [dispatch,if_neg h]
        exact Or.inl rfl
      | reply k ok => cases ok <;> cases f <;> simp only [dispatch] <;> exact Or.inl rfl
      | _ => cases f <;> simp only [dispatch] <;> exact Or.inl rfl
    | held n t f => cases c <;> cases f <;> simp only [dispatch] <;> exact Or.inl rfl
    | _ => cases c <;> simp only [dispatch] <;> exact Or.inl rfl

theorem increasing (d : Ports) (x) : d.rd ≤ (d.commit x).rd := by
  cases x with
  | commit n op bs => cases op <;> simp [Ports.commit,Ports.put]
  | _ => exact Nat.le_refl _

theorem monotone (g p xs r d cs) : d.rd ≤ (StreamCursor.execute g p xs r d cs).handles.rd := by
  induction cs generalizing r d with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    simp only [StreamCursor.execute]
    split
    · exact Nat.le_refl _
    next x u ls _ => exact Nat.le_trans (increasing d x) (ih u (d.commit x))

end StreamDisclosure.Unread
