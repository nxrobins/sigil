import StreamDisclosure.Advance
namespace StreamDisclosure
open StreamCursor StreamLine StreamBudget StreamController

theorem same_step {i : Image} {xs ys : Bytes} {r : Reg} {d f : Ports}
    (v : checked i = true) (rel : Sync xs ys r d f) (e p c) :
    Step xs ys d f (dispatch (invoke i e) p (xs.drop d.rd) r c)
      (dispatch (invoke i e) p (ys.drop f.rd) r c) := by
  rcases r with ⟨s,b⟩
  cases s with
  | exhausted => exact .refused
  | normal state =>
    cases state with
    | stop => exact .refused
    | ready n t =>
      cases c with
      | issue k =>
        simp only [dispatch]
        split
        · exact .move (rel.next id)
        exact .refused
      | cancel => exact .move (rel.next False.elim)
      | _ => exact .refused
    | pending n t flag =>
      cases c with
      | transfer k q =>
        simp only [dispatch]
        split
        next h => exact send_safe v h.2.2 rel e q
        exact .refused
      | cancel =>
        cases flag
        · exact .move (rel.next id)
        exact .refused
      | delay k =>
        simp only [dispatch]
        split
        · exact .move rel
        exact .refused
      | reply k ok =>
        cases ok
        · simp only [dispatch]
          split
          · cases flag <;> exact .move (rel.next False.elim)
          exact .refused
        cases flag <;> exact .refused
      | issue => cases flag <;> exact .refused
    | held n t flag =>
      cases c with
      | cancel =>
        cases flag
        · exact .move (rel.next False.elim)
        exact .refused
      | delay k =>
        simp only [dispatch]
        split
        · exact .move rel
        exact .refused
      | reply k ok =>
        simp only [dispatch]
        split
        · exact .move (rel.next (reply_hold _ _ _ _))
        exact .refused
      | _ => cases flag <;> exact .refused

end StreamDisclosure
