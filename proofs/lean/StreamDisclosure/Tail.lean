import StreamDisclosure.Sensitivity

namespace StreamDisclosure.Unread
open StreamCursor StreamLine StreamController StreamBudget

variable {p : Policy} {i : Image} {xs ys : Bytes} {e : Engine}

/-- Changing the tail beyond a common prefix cannot affect the result if
    the first run stopped short of EOF and consumed at most that prefix. -/
theorem stable (v : checked i = true) (e p r d cs) {k : Nat}
    (room : k < xs.length) (common : xs.take k = ys.take k)
    (bound : (StreamCursor.execute (invoke i e) p xs r d cs).handles.rd ≤ k) :
    StreamCursor.execute (invoke i e) p xs r d cs =
    StreamCursor.execute (invoke i e) p ys r d cs := by
  induction cs generalizing r d with
  | nil => rfl
  | cons c cs ih =>
    simp only [StreamCursor.execute] at bound ⊢
    rcases dispatch_read v e p (xs.drop d.rd) (ys.drop d.rd) r c with same|⟨n,m,u,ls,did,diff⟩
    · rw [←same]
      cases act : dispatch (invoke i e) p (xs.drop d.rd) r c with
      | none => rfl
      | some a =>
        rcases a with ⟨x,u,ls⟩
        rw [act] at bound
        exact congrArg (StreamCursor.prepend r d x ls) (ih u (d.commit x) bound)
    · rw [did] at bound
      let x := Event.commit n (.read p.input p.capacity) ((xs.drop d.rd).take m)
      have lo := monotone (invoke i e) p xs u (d.commit x) cs
      have amt := Nat.le_trans lo bound
      simp only [x,Ports.commit,List.length_take,List.length_drop] at amt
      have s : d.rd + m ≤ k := by omega
      have eq := congrArg (List.take (d.rd + m)) common
      simp only [List.take_take,Nat.min_eq_left s] at eq
      exact False.elim (diff (by rw [List.take_drop,List.take_drop,eq]))

theorem equal_read (v : checked i = true) {e p b cs}
    (size : ys.length ≤ xs.length)
    (common : xs.take (session i e p b xs cs).handles.rd =
      ys.take (session i e p b ys cs).handles.rd) :
    session i e p b xs cs = session i e p b ys cs := by
  let k := (session i e p b xs cs).handles.rd
  let m := (session i e p b ys cs).handles.rd
  change xs.take k = ys.take m at common
  have len := congrArg List.length common
  simp only [List.length_take] at len
  by_cases tail : k < xs.length
  · have eq : xs.take k = ys.take k := by
      rw [common]
      rw [←take_limit ys m,←take_limit ys k]
      congr 1;omega
    exact stable v e p _ _ cs tail eq (Nat.le_refl _)
  have endY : ys.length ≤ m := by omega
  rw [List.take_of_length_le (Nat.le_of_not_gt tail),List.take_of_length_le endY] at common
  rw [common]

end StreamDisclosure.Unread
