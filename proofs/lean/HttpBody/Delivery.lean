import HttpBody.Binding

namespace HttpBody
open HttpExchange HttpWatch HttpHost

theorem reject_code {p g q s l e} (bad : redirect p g q s l = .deny e) : e < 0 := by
  unfold redirect at bad
  split at bad
  · cases bad;decide
  split at bad
  · cases bad;decide
  dsimp only at bad
  split at bad
  · cases bad
    rename_i h
    unfold validate at h
    (repeat' split at h) <;> cases h <;> decide
  · contradiction

theorem phase_code {p g q y e} (bad : step p g q y = .failed e) : e < 0 := by
  unfold step at bad
  split at bad
  · contradiction
  · cases bad; decide
  split at bad
  · split at bad
    · cases bad; exact reject_code (by assumption)
    · contradiction
  split at bad
  · cases bad;omega
  · contradiction

theorem error_code {p g v n i q e} (bad : (run p g v n i q).done = some (.deny e)) :
    e < 0 := by
  induction n generalizing i q with
  | zero => cases bad;decide
  | succ n ih =>
    rw [run] at bad
    split at bad
    · contradiction
    · rename_i reason h
      cases bad
      exact phase_code h
    · rename_i b h
      change finish b = _ at bad
      unfold finish at bad
      (repeat' split at bad) <;> cases bad <;> decide
    · exact ih bad

theorem nonnegative {p g c v s r q} (ready : prepare p g c = .pass q)
    (ok : 0 ≤ (serve p g c v s r).visible.code) :
    (serve p g c v s r).delivery = some .delivered := by
  simp only [serve,ready] at ok ⊢
  split at ok
  · rename_i held
    rw [if_pos held]
    unfold settle at ok ⊢
    rw [observed] at ok ⊢
    split at ok
    · rename_i code fail
      change 0 ≤ code at ok
      split at fail
      · cases h : (run p g.net v 6 0 q).done with
        | none => rw [h] at fail;cases fail; omega
        | some a =>
          rw [h] at fail
          cases fail
          exact False.elim (Int.not_lt_of_ge ok (error_code h))
      · cases fail; omega
    · rename_i bs _
      change some (KeyValue.output c.input r bs).stage = some .delivered
      unfold KeyValue.output at ok ⊢
      dsimp only at ok ⊢
      grind
  · simp [reject] at ok


theorem posted_signal {j i s t xs a} (h : replay j i s xs = some t)
    (sent : Task.post (.done a) ∈ t.worker) :
    Task.post (.done a) ∈ s.worker ∨
      ∃ flag, Event.worker (.post (.done a)) flag ∈ xs := by
  induction xs generalizing s with
  | nil => cases h; exact Or.inl sent
  | cons x xs ih =>
    obtain ⟨u,k,later⟩ := Option.bind_eq_some_iff.mp h
    rcases ih later with prior | ⟨flag,p⟩
    · cases x <;> simp [State.advance,Option.bind_eq_bind,Option.bind_eq_some_iff,guard] at k
      · obtain ⟨_,_,_,rfl⟩ := k; exact Or.inl prior
      · obtain ⟨_,_,_,rfl⟩ := k
        simp at prior
        rcases prior with earlier|rfl
        · exact Or.inl earlier
        · exact Or.inr ⟨_,List.mem_cons_self⟩
      · obtain ⟨_,_,rfl⟩ := k; exact Or.inl prior
    · exact Or.inr ⟨flag,List.mem_cons_of_mem _ p⟩

theorem found {j i t xs bs pool} (h : replay j i ⟨pool,[],.starting⟩ (xs.filterMap erase) = some t)
    (valid : t.Valid j i) (closed : t.rx.reply = some (.pass bs)) :
    ∃ left flag right, xs = (left ++ [.signal (.worker (.post (.done (.pass bs))) flag)]) ++ right := by
  have mem : Message.done (.pass bs) ∈ t.rx.consumed := by
    cases eq : t.rx <;> rw [eq] at closed <;> try contradiction
    rename_i n reason
    cases reason <;> simp [Rx.reply] at closed
    simp [Rx.consumed,Rx.reason,closed]
  obtain ⟨task,part,eq⟩ := List.mem_filterMap.mp (valid.2.2.2.subset mem)
  cases task <;> try contradiction
  cases eq
  obtain ⟨flag,member⟩ := (posted_signal h part).resolve_left (by simp)
  obtain ⟨x,hx,d⟩ := List.mem_filterMap.mp member
  cases x <;> try contradiction
  cases d
  obtain ⟨l,r,rfl⟩ := List.append_of_mem hx
  exact ⟨l,flag,r,by simp⟩

theorem sent_success {b p g c v r a abort fmt xs vs n view t q bs qs}
    (ok : HttpExchange.inspect b p g c v r a abort fmt xs vs = some ((n,view),t))
    (ready : prepare p g c = .pass q) (held : reserve (a.schedule n) = .held)
    (route : Route p g.net v bs 0 q qs) (fits : qs.length ≤ 6) (prompt : qs.length < n) :
    ∃ flag, Action.signal (.worker (.post (.done (.pass bs))) flag) ∈ xs := by
  obtain ⟨old,_⟩ := accepted.mp ok
  obtain ⟨_,_,e,prep,run,_,time,_⟩ := HttpWatch.accepts.mp old
  rw [ready] at prep
  cases prep
  let j := subject p g v q abort
  obtain ⟨pool,s,admit,first,valid,h,answer⟩ := run_result run held
  have w : j.work = ⟨qs,qs.length,some ⟨bs,.eof⟩,some (.pass bs)⟩ :=
    HttpHost.required route fits
  have same : s.rx.reply = some (.pass bs) := by
    rw [(completed valid h).1,← answer,← time]
    apply congrArg some
    change watch n (HttpHost.run p g.net v 6 0 q) = .pass bs
    exact timely (by rw [HttpHost.required route fits]) (by rw [HttpHost.required route fits];exact prompt)
  obtain ⟨l,flag,r,rfl⟩ := found first valid same
  exact ⟨flag,by simp⟩

theorem signal_match {xs bs flag}
    (mem : Action.signal (.worker (.post (.done (.pass bs))) flag) ∈ List.filterMap project xs) :
    Op.post (.pass bs) ∈ xs.filterMap observe := by
  obtain ⟨x,h,e⟩ := List.mem_filterMap.mp mem
  cases x <;> cases e
  exact List.mem_filterMap.mpr ⟨_,h,rfl⟩

/-- A nonnegative result forces a completed body task, an actual
    successful post and delivery. The EOF cannot be Take exhaustion. -/
theorem delivery_trace {b p g c v r a abort fmt xs vs ws n view u}
    (ok : certify b p g c v r a abort fmt (xs.filterMap project) vs ws = some (n,view))
    (reader : trace xs = some u)
    (nonneg : 0 ≤ view.code) (ptr : c.input.bump ≤ c.input.memory.length)
    (low : c.input.bump < 2147483648) :
    let bs := returned view
    u = .closed ⟨bs,.eof⟩ ∧ received xs = bs ∧ bs.length ≤ KeyValue.valueCap ∧
      (∃ k, room KeyValue.valueCap bs k ∧ Tick.pull (.zero k) ∈ xs) ∧
      view.code = KeyValue.pack c.input.bump bs.length ∧
      view.after.memory.take c.input.bump = c.input.memory.take c.input.bump ∧
      diagnostic view = none ∧
      ∃ q qs, prepare p g c = .pass q ∧ Route p g.net v bs 0 q qs ∧
        qs.length ≤ 6 ∧ qs.length < n ∧ KeyValue.Enough c.input r bs ∧
        Source a (subject p g v q abort) fmt xs ⟨bs,.eof⟩ := by
  obtain ⟨_,_,result,q,t,ready,verified,_⟩ := HttpExchange.sound ok
  have successCode := nonnegative ready (s:=a.schedule n) (v:=v) (r:=r)
    (by rwa [result])
  obtain ⟨_,bs,qs,prep,held,route,fits,prompt,space⟩ := delivery successCode
  rw [ready] at prep
  cases prep
  obtain ⟨flag,mem⟩ := sent_success verified ready held route fits prompt
  obtain ⟨rfl,small⟩ := must_close reader trivial (signal_match mem)
  obtain ⟨start,cause,bytes,_⟩ := closed reader
  simp only [EvidenceOf,small,if_true] at cause
  obtain ⟨k,capacity,m⟩ := cause
  obtain ⟨x,inXs,eq⟩ := List.mem_filterMap.mp m
  have hx : x = .pull (.zero k) := by unfold observe at eq; split at eq <;> cases eq; rfl
  obtain ⟨_,_,pack,_,_,_,old,returnedBytes,diag⟩ :=
    HttpHost.success ready held route fits prompt space ptr low
  rw [result] at pack old returnedBytes diag
  dsimp only
  rw [returnedBytes]
  exact ⟨rfl,bytes,small,⟨k,capacity,hx ▸ inXs⟩,pack,old,diag,q,qs,ready,route,fits,prompt,
    space,(authorized verified ready start).2⟩

end HttpBody
