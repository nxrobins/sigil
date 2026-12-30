import StreamDisclosure.Relation
namespace StreamDisclosure
open StreamCursor StreamLine StreamBudget StreamController

variable {i : Image} {xs ys : Bytes} {d f : Ports} {p : Policy} {n b : Nat}
  {t : Task} {z : Bool}

theorem equal_charge (v : checked i = true) (yes : gate p) (e q b)
    (same : through xs = through ys) :
    invoke i e (xs.take (min q p.capacity)) b =
      invoke i e (ys.take (min q p.capacity)) b := by
  have fit (w : Bytes) : (w.take (min q p.capacity)).length ≤ 4096 :=
    Nat.le_trans (by simp;omega : (w.take (min q p.capacity)).length ≤ p.capacity)
      yes.2.2.2.2.2.2
  rw [exact_guest v e (fit xs),exact_guest v e (fit ys)]
  exact congrArg some (same_sample (by rw [through_take,through_take,same]) _)

theorem same_rest (same : through (xs.drop d.rd) = through (ys.drop f.rd)) (k : Nat)
    (clear : 10 ∉ (xs.drop d.rd).take k) :
    through (xs.drop (d.rd + ((xs.drop d.rd).take k).length)) =
      through (ys.drop (f.rd + ((ys.drop f.rd).take k).length)) := by
  have no : 10 ∉ (ys.drop f.rd).take k := by
    rw [← through_lf,through_take,←same,←through_take,through_lf]
    exact clear
  rw [←List.drop_drop,←List.drop_drop,through_skip _ _ clear,through_skip _ _ no,same]

theorem read_safe (v : checked i = true) (yes : gate p)
    (rel : Sync xs ys (.normal (.pending n .read z),b) d f)
    (e q) :
    Step xs ys d f (send (invoke i e) p (xs.drop d.rd) n b z q .read)
      (send (invoke i e) p (ys.drop f.rd) n b z q .read) := by
  have same := rel.line trivial
  cases z with
  | true => exact .move ⟨rel.writer,rel.sink,fun h => False.elim h⟩
  | false =>
    let k := min q p.capacity
    let chunk := (xs.drop d.rd).take k
    have fit : chunk.length ≤ 4096 := by
      have upper := yes.2.2.2.2.2.2
      simp only [chunk,k,List.length_take];omega
    simp only [send,Bool.false_eq_true,if_false,←equal_charge v yes e q b same]
    rw [exact_guest v e fit b]
    apply Step.move
    refine ⟨rel.writer,rel.sink,?_⟩
    intro cont
    apply same_rest same k
    intro hit
    have found := (through_lf chunk).mpr hit
    have has : (through chunk).contains 10 = true := by simpa using found
    have nz : (through chunk).isEmpty = false := by
      simp only [List.isEmpty_eq_false_iff]
      exact List.ne_nil_of_mem found
    by_cases charge : demand chunk ≤ b
    · simp only [predict,if_pos charge,nz,Bool.false_eq_true,if_false,has,needs,later,onward] at cont
      contradiction
    simp only [predict,if_neg charge,needs] at cont

end StreamDisclosure
