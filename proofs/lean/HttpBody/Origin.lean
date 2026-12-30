import HttpExchange.Contract

namespace HttpBody.Origin
open HttpExchange HttpHost HttpWatch

/-- In the task projection the body entry follows exactly the attempt that
    supplied it and the heartbeat, independently of later completion. -/
theorem split_tasks {p g v n i q front tail b}
    (h : tasks p g v n i q = front ++ Task.body b :: tail) :
    ∃ earlier u status loc, front = earlier ++ [.attempt u,.post .hop] ∧
      (∀ d, Task.body d ∉ earlier) ∧
      v (i + (earlier.filterMap request).length) u = .response status loc b ∧
      status < 300 ∧ tail = finishTasks (finish b) ∧
      (run p g v n i q).read = some b := by
  induction n generalizing i q front with
  | zero =>
    have bad : Task.body b ∈ tasks p g v 0 i q := by rw [h]; simp
    simp [tasks] at bad
  | succ n ih =>
    rw [tasks] at h
    have member : Task.body b ∈ tasks p g v (n+1) i q := by rw [tasks,h]; simp
    rw [tasks] at member
    cases e : step p g q (v i q) with
    | pending => simp [e] at member
    | failed => simp [e] at member
    | body r =>
      obtain ⟨s,l,resp,lo⟩ := body_phase.mp e
      rw [e] at h
      cases front with
      | nil => simp at h
      | cons _ xs =>
        cases xs with
        | nil => simp at h
        | cons _ xs =>
          cases xs with
          | nil =>
            simp at h
            obtain ⟨rfl,rfl,rfl,rfl⟩ := h
            exact ⟨[],q,s,l,rfl,by simp,by simpa using resp,lo,rfl,by simp [run,e]⟩
          | cons _ xs =>
            cases f : finish r <;> simp [finishTasks,f] at h
            grind
    | follow r =>
      rw [e] at h
      cases front with
      | nil => simp at h
      | cons _ xs =>
        cases xs with
        | nil => simp at h
        | cons _ xs =>
          simp only [List.cons_append,List.cons.injEq] at h
          obtain ⟨rfl,rfl,rest⟩ := h
          obtain ⟨as,u,s,l,rfl,empty,resp,lo,endEq,d⟩ := ih rest
          refine ⟨.attempt q :: .post .hop :: as,u,s,l,rfl,by simp [empty],?_,lo,endEq,?_⟩
          · simpa [request,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using resp
          · simp [run,e,prepend,d]

theorem script_prefix {j : Job} {front b}
    (h : front ++ [.body b] <+: j.script) :
    ∃ tail, j.actions = front ++ .body b :: tail := by
  have sub : j.actions <+: j.script := List.prefix_append ..
  rcases List.prefix_or_prefix_of_prefix h sub with first | second
  · obtain ⟨tail,e⟩ := first
    exact ⟨tail,by rw [← e];simp⟩
  obtain ⟨tail,e⟩ := second
  cases tail with
  | nil => exact ⟨[],by simpa using e⟩
  | cons a tail =>
    have xt : a :: tail <+: (if j.exits then [Task.dropGuard,.dropSender] else []) := by
      obtain ⟨r,eq⟩ := h
      rw [← e,List.append_assoc,Job.script] at eq
      exact ⟨r,List.append_cancel_left eq⟩
    have mem : Task.body b ∈ (a::tail) := by
      have last := congrArg List.getLast? e
      simp at last
      exact List.mem_of_getLast? last
    have := xt.subset mem
    split at this <;> simp at this

theorem task_at_cut {a j fmt xs s t b flag}
    (h : execution a j fmt (xs ++ [.signal (.worker (.body b) flag)]) = some (s,t)) :
    flag = none ∧ t.live = none ∧ ∃ front, s.worker = front ++ [.body b] := by
  obtain ⟨pool,admit,held,events,steps⟩ := executed.mp h
  obtain ⟨before,_,last⟩ := split_scan steps
  have idle : t.live = none := by
    cases e : before.live <;> simp [HttpExchange.scan,Tape.step,e,request] at last
    cases last; exact e
  rw [List.filterMap_append] at events
  obtain ⟨r,_,_,one⟩ := cut (active admit held j) events
  simp [erase,replay,State.advance,guard,moveGuard,posted,message,
    Option.bind_eq_bind,Option.bind_eq_some_iff] at one
  obtain ⟨⟨_,rfl⟩,rfl⟩ := one
  exact ⟨rfl,idle,r.worker,rfl⟩

/-- Even when the caller timed out, the worker starts reading a body
    only after the matching response and heartbeat. -/
theorem origin {a p g c q v abort fmt xs s t b flag}
    (prep : prepare p g c = .pass q)
    (h : execution a (subject p g v q abort) fmt
      (xs ++ [.signal (.worker (.body b) flag)]) = some (s,t)) :
    let j := subject p g v q abort
    flag = none ∧ t.live = none ∧ j.work.read = some b ∧
      ∃ earlier, ∃ f : Flight, ∃ status loc,
        s.worker = earlier ++ [.attempt f.intended,.post .hop,.body b] ∧
        (∀ r, Task.body r ∉ earlier) ∧
        f.index = (earlier.filterMap request).length ∧
        f.index + 1 = t.closed.length ∧ status < 300 ∧
        t.closed[f.index]? = some (f,.response status loc b) ∧
        v f.index f.intended = .response status loc b ∧
        f.endpoint = some f.intended ∧ AtUse j f.intended := by
  intro j
  obtain ⟨rfl,idle,front,history⟩ := task_at_cut h
  obtain ⟨valid,reqs,safe⟩ := consistent h
  have prior := valid.2.2.1
  rw [history] at prior
  obtain ⟨tail,e⟩ := script_prefix prior
  obtain ⟨earlier,u,status,loc,rfl,unique,resp,lo,_,read⟩ := split_tasks e
  let idx := (earlier.filterMap request).length
  have rr : v idx u = .response status loc b := by simpa [subject,idx] using resp
  have log : t.closed.map (fun x => x.1.intended) = earlier.filterMap request ++ [u] := by
    simpa [Tape.requests,idle,history,request] using reqs
  have len : idx + 1 = t.closed.length := by simpa [idx] using (congrArg List.length log).symm
  have hlt : idx < t.closed.length := by omega
  have found : t.closed[idx]? = some t.closed[idx] := by simp [hlt]
  generalize t.closed[idx] = fy at found
  obtain ⟨f,y⟩ := fy
  have atIdx : f.intended = u := by
    have z := congrArg (fun l => l[idx]?) log
    simp [found,idx] at z
    exact z
  subst u
  obtain ⟨ix,ok,terminal,reply⟩ := safe.1.1 _ _ _ found
  have EQ : y = .response status loc b := reply.trans rr
  rw [EQ] at terminal found
  have endpoint : f.endpoint = some f.intended := by
    cases p : f.endpoint with
    | none => simp [lastAllowed,p] at terminal
    | some u => rw [(ok.2.2.2 _ p).1]
  have used := (destination prep safe (Or.inr ⟨idx,_,found⟩) endpoint).2.2.1
  refine ⟨rfl,idle,read,earlier,f,status,loc,by simp [history],unique,ix,?_⟩
  rw [ix]
  exact ⟨len,lo,found,rr,endpoint,used⟩

end HttpBody.Origin
