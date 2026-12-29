import HttpBody.Delivery

namespace HttpBody.Post
open HttpHost HttpWatch HttpExchange

theorem drained {s j i bs}
    (valid : State.Valid s j i) (got : s.rx.reply = some (.pass bs)) :
    s.rx.consumed = mail j.work := by
  have queue := mail_order valid
  cases h : s.rx <;> rw [h] at got queue <;> try contradiction
  rename_i n reason
  cases reason <;> simp [Rx.reply] at got
  obtain ⟨eqn,done⟩ := final_message (n:=n) queue
  simp [Rx.consumed,Rx.hops,Rx.reason,mail,done,eqn]

theorem live_posts {s t j i bs events m flag}
    (valid : State.Valid s j i) (ev : replay j i s events = some t)
    (got : t.rx.reply = some (.pass bs))
    (mem : Event.worker (.post m) flag ∈ events) : flag = some true := by
  obtain ⟨left,right,rfl⟩ := List.append_of_mem mem
  obtain ⟨u,_,prior,rest⟩ := cut valid ev
  obtain ⟨w,h,_⟩ := Option.bind_eq_some_iff.mp rest
  have v := next_state prior h
  have upper := (sub_map message v.2.2.1).length_le
  rw [(transcript j).1] at upper
  have empty : u.rx.reply = none := by
    cases rx : u.rx.reply with
    | none => rfl
    | some a =>
      rw [immutable rx rest] at got
      have lower := prior.2.2.2.length_le
      rw [drained prior got] at lower
      simp [State.advance,guard,moveGuard,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
      obtain ⟨⟨_,rfl⟩,rfl⟩ := h
      simp [message] at upper
      omega
  simp [State.advance,guard,moveGuard,Option.bind_eq_bind,Option.bind_eq_some_iff,
    posted,message,empty] at h
  exact h.1.2

theorem enqueued {pkg p g c v r a abort fmt xs vs n view t q bs qs}
    (ok : HttpExchange.inspect pkg p g c v r a abort fmt xs vs = some ((n,view),t))
    (ready : prepare p g c = .pass q) (held : reserve (a.schedule n) = .held)
    (route : Route p g.net v bs 0 q qs) (fits : qs.length ≤ 6) (prompt : qs.length < n) :
    Action.signal (.worker (.post (.done (.pass bs))) (some true)) ∈ xs := by
  obtain ⟨flag,mem⟩ := sent_success ok ready held route fits prompt
  obtain ⟨_,_,e,prep,result,_,time,_⟩ := HttpWatch.accepts.mp (accepted.mp ok).1
  rw [ready] at prep
  cases prep
  obtain ⟨pool,s,admit,first,valid,h,answer⟩ := run_result result held
  have rx : s.rx.reply = some (.pass bs) := by
    rw [(completed valid h).1,← answer,← time]
    apply congrArg some
    change watch n (HttpHost.run p g.net v 6 0 q) = .pass bs
    exact timely (by rw [HttpHost.required route fits]) (by rw [HttpHost.required route fits];exact prompt)
  have hit : Event.worker (.post (.done (.pass bs))) flag ∈ xs.filterMap erase :=
    List.mem_filterMap.mpr ⟨_,mem,rfl⟩
  have success := live_posts (active admit held _) first rx hit
  rwa [success] at mem

/-- The linked checker admits a nonnegative result only after an actual
    successful channel send of the exactly delivered bytes. The zero call
    occurs before that send and no later pull is possible. -/
theorem chronological {b p g c v r a abort fmt xs vs ws n view u}
    (ok : certify b p g c v r a abort fmt (xs.filterMap project) vs ws = some (n,view))
    (reader : trace xs = some u) (nonneg : 0 ≤ view.code)
    (ptr : c.input.bump ≤ c.input.memory.length) (low : c.input.bump < 2147483648) :
    let bs := returned view
    ∃ first last k,
      xs = first ++ Tick.outer (.signal (.worker (.post (.done (.pass bs))) (some true))) :: last ∧
      trace first = some (.closed ⟨bs,.eof⟩) ∧ received first = bs ∧
      room KeyValue.valueCap bs k ∧ Tick.pull (.zero k) ∈ first ∧
      (∀ p, Tick.pull p ∉ last) := by
  obtain ⟨_,_,result,q,t,ready,verified,_⟩ := HttpExchange.sound ok
  have successCode := nonnegative ready (s:=a.schedule n) (v:=v) (r:=r)
    (by rwa [result])
  obtain ⟨_,bs,qs,prep,held,route,fits,prompt,space⟩ := delivery successCode
  rw [ready] at prep
  cases prep
  obtain ⟨_,_,_,_,_,_,_,same,_⟩ := HttpHost.success ready held route fits prompt space ptr low
  rw [result] at same
  dsimp only
  rw [same]
  have mem := enqueued verified ready held route fits prompt
  obtain ⟨x,h,eq⟩ := List.mem_filterMap.mp mem
  cases x <;> cases eq
  obtain ⟨before,after,rfl⟩ := List.append_of_mem h
  unfold trace at reader
  rw [List.filterMap_append,append_check] at reader
  obtain ⟨c1,left,right⟩ := Option.bind_eq_some_iff.mp reader
  simp only [List.filterMap_cons,observe] at right
  obtain ⟨c2,signal,tail⟩ := Option.bind_eq_some_iff.mp right
  obtain ⟨rfl,rfl,small⟩ := successful_post signal
  obtain ⟨_,cause,bytes,_⟩ := HttpBody.closed left
  simp only [EvidenceOf,small,if_true] at cause
  obtain ⟨k,bound,hit⟩ := cause
  obtain ⟨y,m,e⟩ := List.mem_filterMap.mp hit
  have id : y = .pull (.zero k) := by unfold observe at e; split at e <;> cases e; rfl
  refine ⟨before,after,k,rfl,left,bytes,bound,id ▸ m,?_⟩
  intro pull member
  obtain ⟨pre,post,rfl⟩ := List.append_of_mem member
  rw [List.filterMap_append,append_check] at tail
  obtain ⟨i,l,r⟩ := Option.bind_eq_some_iff.mp tail
  have done := (ledger (exact_bytes left).1 l).2.2 _ rfl
  rw [done] at r
  simp [observe,HttpBody.check,HttpBody.move] at r

end HttpBody.Post
