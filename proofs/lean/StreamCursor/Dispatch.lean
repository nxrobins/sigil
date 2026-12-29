import StreamCursor.Transfer
namespace StreamCursor
open StreamLine StreamBudget StreamController

theorem idle (g p rest b x c) : dispatch g p rest (.normal (.stop x),b) c = none := by
  cases c <;> rfl

theorem low (g p s m b c) : branch g p (s,.exhausted b) m c = none := by
  unfold branch
  cases sel : select p m s c with
  | none => rfl
  | some x => simp [Online.feed,Online.tick]

theorem wrong_ticket (g p m n t z b k q) (bad : k ≠ n) :
    branch g p (.pending n t z,mode b z) m (.transfer k q) = none := by
  by_cases pos : 0 < q <;> simp [branch,select,pos,Online.feed,step,bad]

theorem dispatch_ok {i : Image} {p : Policy} {r : Reg} {f : Online.Frame}
    (v : checked i = true) (a : Granted p) (yes : gate p) (rel : Align r f)
    (e m c) :
    Paired (dispatch (invoke i e) p m.rest r c) (act (invoke i e) p f m c) := by
  rw [branch_eq v a]
  cases rel with
  | low s b => rw [closed,low];exact .reject
  | stop x b z =>
    rw [idle]
    cases c <;> simp [branch,select,Online.feed,step] <;> exact .reject
  | ready n t b =>
    cases c with
    | issue k =>
      by_cases same : k = n
      · subst k
        simp [dispatch,yes,token_eq,branch,select,Online.feed,step,Online.tick,getRead]
        exact .emit (.pending n t false b)
      simp [dispatch,same,branch,select,Online.feed,step]
      exact .reject
    | cancel => exact .emit (.stop _ _ true)
    | _ => exact .reject
  | pending n t z b =>
    cases c with
    | transfer k q =>
      by_cases same : k = n
      · subst k
        cases q with
        | zero => simp [dispatch,branch,select];exact .reject
        | succ q =>
          simp only [dispatch,yes,ne_eq,Nat.succ_ne_zero,not_false_eq_true,
            and_self,if_true]
          exact move v a e m n b t z _ (Nat.succ_pos _)
      rw [wrong_ticket _ _ _ _ _ _ _ _ _ same]
      simp [dispatch,same]
      exact .reject
    | issue => cases z <;> exact .reject
    | cancel =>
      cases z
      · exact .emit (.pending _ _ true _)
      exact .reject
    | delay k =>
      by_cases same : k = n
      · subst k
        cases z <;> simp [dispatch,branch,select,Online.feed,step,Online.tick,mode,getRead]
        all_goals exact .emit (.pending ..)
      simp [dispatch,branch,select,Online.feed,step,same]
      exact .reject
    | reply k ok =>
      cases ok with
      | true => cases z <;> exact .reject
      | false =>
        by_cases same : k = n
        · subst k
          cases z <;> simp [dispatch,branch,select,Online.feed,step,Online.tick,mode,getRead]
          · exact .emit (.stop _ _ false)
          exact .emit (.stop _ _ true)
        simp [dispatch,branch,select,Online.feed,step,same]
        exact .reject
  | held n t z b =>
    cases c with
    | issue | transfer => cases z <;> exact .reject
    | cancel =>
      cases z
      · exact .emit (.held n t true b)
      exact .reject
    | delay k =>
      by_cases same : k = n
      · subst k
        cases z <;> simp [dispatch,branch,holder,select,Online.feed,step,Online.tick,mode,getRead]
        · exact .emit (.held n t false b)
        exact .emit (.held n t true b)
      simp [dispatch,branch,holder,select,Online.feed,step,same]
      exact .reject
    | reply k ok =>
      by_cases same : k = n
      · subst k
        cases z <;> simp [dispatch,branch,holder,select,Online.feed,step,Online.tick,mode,getRead]
        · exact .emit (resume_ok n b t false ok)
        exact .emit (resume_ok n b t true ok)
      simp [dispatch,branch,holder,select,Online.feed,step,same]
      exact .reject

end StreamCursor
