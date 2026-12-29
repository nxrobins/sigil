import ActorBatches.Cursor
import ActorBatches.Queue

namespace ActorBatches
open ActorTransfer

def historyOf (s : Service) : List Call → Service × List Receipt
  | [] => (s,[])
  | a :: xs =>
    let (t,r) := turn s a
    let (u,rs) := historyOf t xs
    (u,r::rs)

def script (rs : List Receipt) := rs.flatMap Receipt.micro
def traceOf (rs : List Receipt) := rs.flatMap Receipt.trace
def tickets (rs : List Receipt) := rs.flatMap Receipt.accepted

theorem compose {s} (ok : sound s) (xs) :
    let result := historyOf s xs
    run s (script result.2) = (result.1,traceOf result.2) ∧
    result.2.map Receipt.request = xs ∧ sound result.1 := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,rfl,ok⟩
  | cons a xs ih =>
    obtain ⟨req,exp,nextOK⟩ := linearize ok a
    obtain ⟨out,rs,v⟩ := ih nextOK
    simp only [historyOf,script,traceOf,List.flatMap_cons,List.map_cons,req,rs]
    rw [append_run,exp]
    simp only [script,traceOf] at out
    simp [out,v]

theorem inputs {s xs} (ok : sound s) (valid : xs.all fits = true) :
    let rs := (historyOf s xs).2
    (script rs).all admitted = true ∧
    (traceOf rs).flatMap Event.add = (tickets rs).map Ticket.job ∧
    ((tickets rs).map Call.post).Sublist xs := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,rfl,.slnil⟩
  | cons a xs ih =>
    obtain ⟨fit,rest⟩ := Bool.and_eq_true _ _ |>.mp valid
    obtain ⟨allowed,add,post⟩ := offered ok fit
    obtain ⟨yes,more,sub⟩ := ih (linearize ok a).2.2 rest
    simp only [script,traceOf,tickets] at *
    simp only [historyOf,List.flatMap_cons,List.all_append,allowed,yes,Bool.and_self,
      List.flatMap_append,add,more,List.map_append,true_and]
    cases a with
    | service n => exact sub.cons _
    | post t =>
      simp only [turn] at sub ⊢
      cases (next s (packet t)).2 <;>
        first | exact sub.cons _ | exact sub.cons_cons _

theorem append_history (s : Service) (xs ys : List Call) :
    historyOf s (xs ++ ys) =
      ((historyOf (historyOf s xs).1 ys).1,(historyOf s xs).2 ++ (historyOf (historyOf s xs).1 ys).2) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => simp [historyOf,ih]

theorem projected {s xs} (ok : sound s) (fit : xs.all fits = true) :
    let result := historyOf s xs
    s.queue ++ (tickets result.2).map Ticket.job =
      (traceOf result.2).flatMap Event.remove ++ result.1.queue := by
  have runEq := (compose ok xs).1
  have q := (history ok (script (historyOf s xs).2)).2.1
  rw [runEq] at q
  simp only at q
  rw [(inputs ok fit).2.1] at q
  exact q

theorem once {p s xs} (ok : sound s) (fit : xs.all fits = true)
    (policy : Ordered p xs) (id) :
    let accepted := tickets (historyOf s xs).2
    ((stream (accepted.map Call.post) id).map Ticket.ordinal).Nodup := by
  have sub := (inputs ok fit).2.2
  exact (no_duplicate policy id).sublist
    ((sub.filterMap (selectClient id)).map Ticket.ordinal)

theorem inside {s} (ok : sound s) {xs ys} (cut : xs <+: ys) :
    script (historyOf s xs).2 <+: script (historyOf s ys).2 ∧
    traceOf (historyOf s xs).2 <+: traceOf (historyOf s ys).2 ∧
    sound (historyOf s xs).1 := by
  obtain ⟨zs,rfl⟩ := cut
  rw [append_history]
  simp only [script,traceOf,List.flatMap_append]
  exact ⟨⟨_,rfl⟩,⟨_,rfl⟩,(compose ok xs).2.2⟩

end ActorBatches
