import HttpWatch.Outcome

namespace HttpWatch
open HttpHost

def applyAnswer (c : Call) (r : KeyValue.Resource) (v : Answer) : View :=
  match v with
  | .deny e => ⟨e,c.input⟩
  | .pass bs =>
    let u := KeyValue.output c.input r bs
    ⟨u.value,u.after⟩

def subject (p : Parser) (g : Policy) (v : Peer) (q : Request) (abort : Bool) : Job :=
  ⟨p,g.net,v,q,abort⟩

theorem constant_slot (a : Admission) (t) :
    reserve (a.schedule t) = reserve (a.schedule 0) := rfl

theorem run_result {a j xs e} (ok : resolve a j xs = some e)
    (held : reserve (a.schedule 0) = .held) :
    ∃ pool u, a.admit = some pool ∧ replay j a.ticket ⟨pool,[],.starting⟩ xs = some u ∧
      u.Valid j a.ticket ∧ close u.rx = some e ∧ watch e.received j.work = e.outcome := by
  simp only [resolve,held,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨p,add,u,exec,h⟩ := ok
  have valid := invariant (active add held j) exec
  exact ⟨p,u,add,exec,valid,h,(completed valid h).2.2.1⟩

theorem fail_closed {a j xs e} (ok : resolve a j xs = some e)
    (blocked : reserve (a.schedule 0) ≠ .held) :
    xs = [] ∧ e.outcome = .deny (-502) ∧ e.received = 0 ∧
    ∃ pool, a.admit = some pool ∧ pool.Safe ∧ pool.slots[a.ticket]? = some .spent := by
  simp only [resolve,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨p,admit,h⟩ := ok
  have back := rotated admit 0
  rw [if_neg blocked] at back
  split at h
  · contradiction
  all_goals
    split at h
    · rename_i empty
      cases h
      exact ⟨by simpa using empty,rfl,rfl,p,admit,(history admit).1,back⟩
    · contradiction

theorem visible {p g c q a v abort xs e} (ready : prepare p g c = .pass q)
    (ok : resolve a (subject p g v q abort) xs = some e) (r) :
    (serve p g c v (a.schedule e.received) r).visible = applyAnswer c r e.outcome := by
  by_cases held : reserve (a.schedule 0) = .held
  · obtain ⟨_,_,_,_,_,_,reply⟩ := run_result ok held
    rw [admitted ready ((constant_slot a _).trans held)]
    change watch e.received (run p g.net v 6 0 q) = _ at reply
    simp only [settle,Admission.schedule,reply]
    cases e.outcome <;> rfl
  · have h := (fail_closed ok held).2.1
    simp [serve,ready,constant_slot a e.received,held,h,reject,applyAnswer]

theorem guarded {p g c q a v abort xs ys u pool}
    (ready : prepare p g c = .pass q) (admit : Admission.admit a = some pool)
    (held : reserve (a.schedule 0) = .held)
    (ok : replay (subject p g v q abort) a.ticket ⟨pool,[],.starting⟩ (xs ++ ys) = some u) :
    let j := subject p g v q abort
    ∃ s, replay j a.ticket ⟨pool,[],.starting⟩ xs = some s ∧
       s.Valid j a.ticket ∧
       s.rx.hops ≤ 6 ∧ s.rx.consumed.length ≤ 7 ∧
       (s.worker.filterMap request).length ≤ 6 ∧
       (∀ u ∈ s.worker.filterMap request, Authorized g.net u.url u.method) ∧
       (∀ u ∈ (s.worker.filterMap request).drop 1, u.fields = []) := by
  let j := subject p g v q abort
  obtain ⟨s,steps,valid,_⟩ := cut (active admit held j) ok
  have bound := windows (mail_order valid) (max_hops j)
  exact ⟨s,steps,valid,bound.1,bound.2,attempts (j:=j) (granted ready).1 valid.2.2.1⟩

theorem queued {a pool j reply} (admit : Admission.admit a = some pool)
    (held : reserve (a.schedule 0) = .held) (done : (Job.work j).done = some reply) :
    ∃ e, resolve a j (timelyEvents j) = some e ∧ e.outcome = reply ∧
      e.received = j.work.beats+1 := by
  have room : j.work.beats < 7 := Nat.lt_succ_of_le (max_hops j)
  simp [resolve,admit,held,progress j a.ticket pool done,close,room]

theorem abandon {a pool} (admit : Admission.admit a = some pool)
    (held : reserve (a.schedule 0) = .held) (j) :
    resolve a j [.caller .dropTx,.caller .expire,.caller .dropRx] =
      some ⟨.error 0,.deny (-502),0⟩ := by
  simp [resolve,admit,held,early_timeout,close]

end HttpWatch
