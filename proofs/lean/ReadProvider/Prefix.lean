import ReadProvider.Read

namespace ReadProvider.IO
open CsvRead

variable {q r : State} {h : Handle} {es : List Record} {p : Path} {source : Bytes}
  {t : Transfer}

theorem split_run {xs ys : List Record} : run h q (xs ++ ys) =
    (run h q xs).bind (fun next => run h next ys) := by
  simp [run,List.foldlM_append]

theorem closed_last {ys : List Record} {b} (done : q.phase = .closed b)
    (ok : run h q ys = some r) : ys = [] ∧ r = q := by
  cases ys with
  | nil => simp [run] at ok; exact ⟨rfl,ok.symm⟩
  | cons e ys =>
    by_cases eq : e.1 = h <;> simp [run,List.foldlM_cons,step,eq,advance,done] at ok

def Healthy (q : State) : Prop :=
  (q.phase = .ended true → q.rest = []) ∧
  (q.phase = .closed true → q.rest = []) ∧
  ∀ n, q.phase = .pending n → 0 < n ∧ n ≤ 9223372036854775807

theorem healthy (ok : run h q es = some r) (valid : Healthy q) : Healthy r := by
  induction es generalizing q with
  | nil => simp [run] at ok; cases ok; exact valid
  | cons e es ih =>
    simp only [run,List.foldlM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨mid,move,tail⟩ := ok
    obtain ⟨same,_,_,eof,size⟩ := transition move
    apply ih tail
    refine ⟨eof,?_,size⟩
    intro done
    simp only [step,same,if_true] at move
    unfold advance at move
    split at move
    all_goals try dsimp only at move
    all_goals try split at move
    all_goals try contradiction
    all_goals cases move <;> simp at done
    subst_vars
    exact valid.1 (by assumption)

theorem cut (ok : run h (start source) es = some r) {xs}
    (early : xs <+: es) :
    ∃ state, run h (start source) xs = some state ∧ Healthy state ∧
      state.kept = xs.flatMap payload ∧ state.kept <+: r.kept ∧
      state.kept ++ state.rest = source ∧ (∀ e ∈ xs, e.1 = h) ∧
      (∀ b, state.phase = .closed b → xs = es) := by
  obtain ⟨ys,rfl⟩ := early
  rw [split_run,Option.bind_eq_some_iff] at ok
  obtain ⟨mid,head,tail⟩ := ok
  have before := chain head
  have len : mid.kept = xs.flatMap payload := before.2.1
  refine ⟨mid,head,healthy head (by simp [Healthy,start]),len,
    ⟨ys.flatMap payload,(chain tail).2.1.symm⟩,by rw [len]; exact before.2.2,before.1,?_⟩
  intro b done
  rw [(closed_last done tail).1,List.append_nil]

theorem result (ok : replay p h source es = some t) :
    t.opened = some ⟨p,h.key⟩ ∧
    (t = .complete ⟨p,h.key⟩ source ∧ es.flatMap payload = source ∨
      t = .interrupted ⟨p,h.key⟩ (es.flatMap payload) ∧ es.flatMap payload <+: source) := by
  obtain ⟨state,walk,last⟩ := Option.bind_eq_some_iff.mp ok
  have valid := healthy walk (by simp [Healthy,start])
  have info := chain walk
  have bytes : state.kept = es.flatMap payload := info.2.1
  have full : es.flatMap payload ++ state.rest = source := info.2.2
  unfold finish at last
  split at last
  next endOK =>
    cases last
    rw [valid.2.1 endOK,List.append_nil] at full
    simp [Transfer.opened,bytes,full]
  next =>
    cases last
    exact ⟨rfl,Or.inr ⟨by rw [bytes],state.rest,full⟩⟩
  next => contradiction

theorem outstanding (head : run h (start source) es = some q) {n}
    (waiting : q.phase = .pending n) :
    replay p h source es = none ∧ 0 < n ∧ n ≤ 9223372036854775807 ∧
    q.kept = es.flatMap payload ∧ q.kept <+: source := by
  have valid := (healthy head (by simp [Healthy,start])).2.2 n waiting
  have info := chain head
  have bytes : q.kept = es.flatMap payload := info.2.1
  exact ⟨by simp [replay,head,finish,waiting],valid.1,valid.2,bytes,
    ⟨q.rest,by rw [bytes]; exact info.2.2⟩⟩

end ReadProvider.IO
