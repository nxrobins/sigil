import HttpWatch.Admission

namespace HttpWatch
open HttpHost

def beforeReturn (t : Task) := Event.worker t (posted .starting t)
def caller (m : Message) := Event.caller (.take m)

theorem append_replay {s t u j i xs ys}
    (a : replay j i s xs = some t) (b : replay j i t ys = some u) :
    replay j i s (xs ++ ys) = some u := by
  induction xs generalizing s with
  | nil => cases a; exact b
  | cons e xs ih =>
    obtain ⟨m,h,rest⟩ := Option.bind_eq_some_iff.mp a
    exact Option.bind_eq_some_iff.mpr ⟨m,h,ih rest⟩

theorem produce (j : Job) (i : Nat) (pool : Pool) {xs ys}
    (part : xs ++ ys <+: j.script) (quiet : Task.dropGuard ∉ ys) :
    replay j i ⟨pool,xs,.starting⟩ (ys.map beforeReturn) =
      some ⟨pool,xs ++ ys,.starting⟩ := by
  induction ys generalizing xs with
  | nil => simp [replay]
  | cons t ys ih =>
    simp only [List.mem_cons,not_or] at quiet
    have sub : (xs ++ [t]) ++ ys <+: j.script := by simpa using part
    have h : xs ++ [t] <+: j.script := (List.prefix_append ..).trans sub
    have a : (State.mk pool xs .starting).advance j i (beforeReturn t) =
        some ⟨pool,xs ++ [t],.starting⟩ := by
      simp [State.advance,beforeReturn,moveGuard,Ne.symm quiet.1,h,guard]
    simpa only [List.map_cons,replay,a,Option.bind_some,List.append_assoc,List.singleton_append]
      using ih sub quiet.2

theorem drain (j : Job) (i : Nat) (pool : Pool) (ts : List Task) (a : Answer) (m n : Nat)
    (ready : ts.filterMap message = List.replicate (m+n) .hop ++ [.done a])
    (room : m+n < 7) :
    replay j i ⟨pool,ts,.waiting m⟩
        ((List.replicate n Message.hop).map caller ++ [caller (.done a),.caller .dropRx]) =
      some ⟨pool,ts,.closed (m+n) (.done a)⟩ := by
  induction n generalizing m with
  | zero => simp [replay,caller,State.advance,Rx.take,ready,show m < 7 by omega]
  | succ n ih =>
    have lt : m < m + (n + 1) := by omega
    have atIndex : (ts.filterMap message)[m]? = some Message.hop := by
      rw [ready,List.getElem?_append_left (by simp [lt])]
      simp [lt]
    have one : (State.mk pool ts (.waiting m)).advance j i (caller .hop) =
        some ⟨pool,ts,.waiting (m+1)⟩ := by
      simp [caller,State.advance,Rx.take,atIndex,show m < 7 by omega]
    have sum : m + (n+1) = m+1+n := by omega
    rw [List.replicate_succ,List.map_cons,List.cons_append,replay,one,sum]
    exact ih _ (sum ▸ ready) (by omega)

def timelyEvents (j : Job) :=
  j.actions.map beforeReturn ++ [.caller .dropTx] ++
    (mail j.work).map caller ++ [.caller .dropRx]

/-- For every completed service there is a valid interleaving in which
    the whole FIFO is posted before the parent even drops its sender. -/
theorem progress (j : Job) (i : Nat) (pool : Pool) {a} (done : j.work.done = some a) :
    replay j i ⟨pool,[],.starting⟩ (timelyEvents j) =
      some ⟨pool,j.actions,.closed j.work.beats (.done a)⟩ := by
  have ready : j.actions.filterMap message = List.replicate j.work.beats Message.hop ++ [.done a] := by
    rw [show j.actions.filterMap message = mail j.work from (sender ..).1]
    simp [mail,done]
  have initial := produce j i pool (xs:=[]) (ys:=j.actions)
    (by simp [Job.script]) (last_guard j).1
  have take := drain j i pool j.actions a 0 j.work.beats (by simpa)
    (by have := max_hops j; omega)
  unfold timelyEvents
  simp only [List.append_assoc]
  apply append_replay initial
  simpa [replay,State.advance,Rx.take,mail,done] using take

theorem early_timeout (j : Job) (i : Nat) (pool : Pool) :
    replay j i ⟨pool,[],.starting⟩ [.caller .dropTx,.caller .expire,.caller .dropRx] =
      some ⟨pool,[],.closed 0 .timeout⟩ := by rfl

end HttpWatch
