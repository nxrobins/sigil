import StreamController.Guarantee
namespace StreamController.Binding
open StreamLine StreamBudget StreamController
variable {i j : Image} {e f : Engine} {p q : Policy} {b c : Nat} {xs ys : Bytes}
  {u w : List Pulse} {o : Observation}

theorem identity (h : StreamController.drive i e p b xs u = some o)
    (a : StreamController.drive j f q c ys w = some o) :
    i = j ∧ e = f ∧ p = q ∧ b = c ∧ xs = ys ∧ u.length = w.length := by
  obtain ⟨hi,he,hp,hb,_⟩ := Incremental.identity (StreamController.observed h)
    (StreamController.observed a)
  obtain ⟨_,x,n⟩ := effects h
  obtain ⟨_,y,m⟩ := effects a
  exact ⟨hi,he,hp,hb,x.1.symm.trans y.1,n.symm.trans m⟩

theorem resources (h : StreamController.drive i e p b xs u = some o) :
    let r := o.record.report
    requests r.log.events ≤ 2*o.memory.sink.length+4 ∧
    requests r.log.events ≤ 2*(through xs).length+4 ∧
    r.log.left + paid r.log.calls = b ∧
    o.memory.sink <+: through xs := by
  obtain ⟨_,m,pref,bound,limit,_⟩ := prefix_safe h List.prefix_rfl
  have same := (effects h).2.1.2.2
  rw [same] at bound pref
  exact ⟨bound,limit,by rw [Nat.add_comm]; exact (account (StreamBudget.bound.mp (checked_record h)).2).1,pref⟩

theorem no_claim (extra : o.unused ≠ []) : answer i e p b xs u o = none := by
  unfold answer
  split
  next yes => exact False.elim (extra (certified.mp yes.1).2)
  rfl

theorem no_guest (valid : checked i = true) (word : b < 2^64) (no : ¬Granted p)
    (h : StreamController.drive i e p b xs u = some o) :
    o.record.report.log.events = [] ∧ o.record.report.log.calls = [] ∧
    o.record.report.log.left = b ∧ o.memory.rest = xs ∧ o.memory.sink = [] ∧ o.unused = u ∧
    answer i e p b xs u o = none := by
  rw [StreamController.denied valid word no] at h
  cases h
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  simp [answer]

end StreamController.Binding
