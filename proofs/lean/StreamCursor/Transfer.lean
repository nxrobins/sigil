import StreamCursor.Alignment
namespace StreamCursor
open StreamLine StreamController StreamBudget

theorem take_limit (buf : Bytes) (q : Nat) :
    buf.take (min q buf.length) = buf.take q := by
  by_cases h : q ≤ buf.length
  · rw [Nat.min_eq_left h]
  rw [Nat.min_eq_right (by omega), List.take_of_length_le (by omega),
    List.take_of_length_le (by omega)]

theorem write_legal (p : Policy) (buf : Bytes) (found q) :
    StreamLine.legal p (.write buf found) (buf.take q) = !(buf.take q).isEmpty := by
  have pre := List.take_prefix q buf
  simp [StreamLine.legal, List.isPrefixOf_iff_prefix.mpr pre]

theorem move_read {i : Image} {p : Policy} (v : checked i = true) (a : Granted p)
    (e m n b z q) (pos : 0 < q) :
    Paired (send (invoke i e) p m.rest n b z q .read)
      (branch (invoke i e) p (.pending n .read z,mode b z) m (.transfer n q)) := by
  let xs := m.rest.take (min p.capacity q)
  have fits : xs.length ≤ p.capacity := by simp [xs];omega
  have ok : StreamLine.legal p .read xs = true := by simp [StreamLine.legal,fits]
  have small : xs.length ≤ 4096 := Nat.le_trans fits a.2.2.2.2
  have value := exact_guest v e small b
  have paid := paid_next xs b
  cases z with
  | true =>
    simp [send,branch,select,bytes,pos,Online.feed,step,request,StreamLine.legal,Nat.min_le_left,Online.tick,mode,Nat.min_comm q]
    exact Paired.emit (Align.held n (advance .read xs) true b)
  | false =>
    simp only [send,branch,select,bytes,if_pos pos,Online.feed,step,Online.tick,
      request,getRead,mode,Bool.false_eq_true,if_false,Nat.min_comm q p.capacity]
    unfold xs at value paid ok
    simp [value,paid,StreamLine.legal,Nat.min_le_left]
    cases h : (predict (m.rest.take (min p.capacity q)) b).answer with
    | none =>
      simp
      exact Paired.emit (Align.low ..)
    | some ys =>
      have same : offer ys = advance .read (m.rest.take (min p.capacity q)) := by
        unfold predict at h
        split at h
        · cases h; exact offer_eq _
        contradiction
      simp [←same,offer]
      exact Paired.emit (Align.held _ _ false _)

theorem move {i : Image} {p : Policy} (v : checked i = true) (a : Granted p)
    (e m n b t z q) (pos : 0 < q) :
    Paired (send (invoke i e) p m.rest n b z q t)
      (branch (invoke i e) p (.pending n t z,mode b z) m (.transfer n q)) := by
  cases t with
  | read => exact move_read v a e m n b z q pos
  | start | closeIn | closeOut =>
    cases z <;>
      simp [send,branch,select,bytes,pos,Online.feed,step,request,StreamLine.legal,
        Online.tick,mode,getRead,token]
    all_goals exact Paired.emit (Align.held _ _ _ _)
  | write buf f =>
    by_cases empty : (buf.take q).isEmpty = true
    · cases z <;> simp [send,take_limit,branch,select,bytes,pos,Online.feed,step,
        request,write_legal,Online.tick,mode,getRead,empty]
      all_goals exact Paired.reject
    cases z <;> simp [send,take_limit,branch,select,bytes,pos,Online.feed,step,
      request,write_legal,Online.tick,mode,getRead,token,empty,←write_next]
    · exact Paired.emit (Align.held _ _ false _)
    · exact Paired.emit (Align.held _ _ _ _)

end StreamCursor
