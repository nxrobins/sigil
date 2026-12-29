import StreamDisclosure.Read
namespace StreamDisclosure
open StreamCursor StreamLine StreamBudget StreamController

variable {i : Image} {xs ys : Bytes} {d f : Ports} {p : Policy} {n b : Nat}
  {t : Task} {z : Bool} {r : Reg}

theorem Sync.next (rel : Sync xs ys r d f) {u : Reg}
    (imp : needs u.1 → needs r.1) : Sync xs ys u d f :=
  ⟨rel.writer,rel.sink,fun h => rel.line (imp h)⟩

theorem Sync.write (rel : Sync xs ys r d f) {u : Reg} (part)
    (imp : needs u.1 → needs r.1) :
    Sync xs ys u (d.put part) (f.put part) := by
  refine ⟨congrArg (· + part.length) rel.writer,?_,fun h => rel.line (imp h)⟩
  simp only [Ports.put,rel.writer,rel.sink]

theorem next_hold (n z t) :
    needs (.normal (holder n z t)) → later t := by
  cases z
  · exact id
  · exact False.elim

theorem send_safe (v : checked i = true) (yes : gate p)
    (rel : Sync xs ys (.normal (.pending n t z),b) d f) (e q) :
    Step xs ys d f (send (invoke i e) p (xs.drop d.rd) n b z q t)
      (send (invoke i e) p (ys.drop f.rd) n b z q t) := by
  cases t with
  | read => exact read_safe v yes rel e q
  | start => exact .move (rel.next (fun _ => trivial))
  | closeIn => exact .move (rel.next (fun h => next_hold n z (some .closeOut) h))
  | closeOut => exact .move (rel.next (fun h => next_hold n z none h))
  | write buf flag =>
    simp only [send]
    split
    · exact .refused
    apply Step.move
    apply rel.write
    intro req
    have h := next_hold n z (some (advanceWrite buf flag
      (buf.take (min q buf.length)).length)) req
    change flag = false
    cases flag
    · rfl
    unfold advanceWrite at h
    split at h <;> contradiction

theorem reply_hold (n z t ok) :
    needs (.normal (settleAt n z ok t)) →
      needs (.normal (.held n t z)) := by
  cases z
  · cases ok
    · exact False.elim
    · cases t
      · exact False.elim
      · exact id
  · exact False.elim

end StreamDisclosure
