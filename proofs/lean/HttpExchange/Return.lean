import HttpExchange.Coherence

namespace HttpExchange
open HttpWatch HttpHost

theorem extend_watch {j i s u xs ys}
    (first : replay j i s xs = some u)
    (more : (replay j i s (xs ++ ys)).isSome) :
    ∃ t, replay j i u ys = some t ∧ replay j i s (xs ++ ys) = some t := by
  induction xs generalizing s with
  | nil => cases first;exact ⟨_,Option.some_get more |>.symm,Option.some_get more |>.symm⟩
  | cons a xs ih =>
    obtain ⟨v,h,k⟩ := Option.bind_eq_some_iff.mp first
    simp [replay,h] at more
    obtain ⟨t,d,_⟩ := ih k more
    exact ⟨t,d,append_replay (Option.bind_eq_some_iff.mpr ⟨v,h,k⟩) d⟩

/-- Each lawful continuation beyond an accepted path has exactly the
    same public view, even when the guard is released and slots reused
    by other calls. All later attempts remain authorized. -/
theorem after_return {b p g c v r a abort xs vs t view q pool ys last}
    (ok : HttpWatch.inspect b p g c v r a abort xs vs = some (t,view))
    (ready : prepare p g c = .pass q)
    (reserveOk : a.admit = some pool)
    (held : reserve (a.schedule 0) = .held)
    (continuation : replay (subject p g v q abort) a.ticket ⟨pool,[],.starting⟩ (xs ++ ys) =
      some last) :
    HttpWatch.inspect b p g c v r a abort (xs ++ ys) vs = some (t,view) ∧
    last.pool.Safe ∧ last.pool.slots[a.ticket]? = some last.phase ∧
    (∀ u ∈ last.worker.filterMap request, Authorized g.net u.url u.method) ∧
    (∀ u ∈ (last.worker.filterMap request).drop 1, u.fields = []) := by
  obtain ⟨link,req,e,prep,run,path,time,visible⟩ := accepts.mp ok
  rw [ready] at prep
  cases prep
  obtain ⟨p₀,u,admit,first,valid,closed,_⟩ := run_result run held
  rw [reserveOk] at admit
  cases admit
  have chosen := (completed valid closed).1
  obtain ⟨m,tail,eq⟩ := extend_watch first (Option.isSome_of_eq_some continuation)
  rw [continuation] at eq
  cases eq
  have frozen := immutable chosen tail
  have safe := invariant valid tail
  have permit := attempts (j:=subject p g v q abort) (granted ready).1 safe.2.2.1
  refine ⟨accepts.mpr ⟨link,q,e,ready,?_,path,time,visible⟩,safe.1,safe.2.1,permit.2⟩
  simp [resolve,reserveOk,held,continuation,frozen,closed]


theorem issued {b p g c v r a abort fmt xs vs ans t q}
    (ok : inspect b p g c v r a abort fmt xs vs = some (ans,t))
    (ready : prepare p g c = .pass q)
    (held : reserve (a.schedule 0) = .held) :
    ∃ s, execution a (subject p g v q abort) fmt xs = some (s,t) := by
  obtain ⟨_,_,prep,h⟩ := accepted.mp ok
  rw [ready] at prep
  cases prep
  rwa [if_pos held] at h

theorem holds {b p g c v r a abort fmt xs ys vs ans t q}
    (ok : inspect b p g c v r a abort fmt (xs ++ ys) vs = some (ans,t))
    (ready : prepare p g c = .pass q)
    (held : reserve (a.schedule 0) = .held) :
    let j := subject p g v q abort
    ∃ u w, execution a j fmt xs = some (u,w) ∧ w.Safe j fmt ∧
      w.requests.length ≤ 6 ∧ Ledger w t ys ∧
      ∀ f target, w.member f → f.endpoint = some target →
        AtUse j target ∧ f.observed <+: f.sent ∧ f.sent <+: fmt f.index target := by
  intro j
  obtain ⟨_,result⟩ := issued ok ready held
  obtain ⟨u,w,prior,_,_,_,safe,l⟩ := every_cut result
  refine ⟨u,w,prior,safe,bounded safe,l,?_⟩
  exact fun _ _ m h => (destination ready safe m h).2.2

theorem detached {b p g c v r a abort fmt xs ys vs n view t q u w}
    (ok : inspect b p g c v r a abort fmt xs vs = some ((n,view),t))
    (ready : prepare p g c = .pass q)
    (held : reserve (a.schedule 0) = .held)
    (later : execution a (subject p g v q abort) fmt (xs ++ ys) = some (u,w)) :
    inspect b p g c v r a abort fmt (xs ++ ys) vs = some ((n,view),w) ∧
    w.Safe (subject p g v q abort) fmt ∧ u.pool.Safe ∧ Ledger t w ys := by
  obtain ⟨s,start⟩ := issued ok ready held
  obtain ⟨pool,admit,_,run,_⟩ := executed.mp later
  rw [List.filterMap_append] at run
  obtain ⟨answer,safe,_⟩ := after_return (accepted.mp ok).1 ready admit held run
  refine ⟨accepted.mpr ⟨by rwa [List.filterMap_append],q,ready,?_⟩,
    (consistent later).2.2,safe,(after start later).2.2⟩
  rw [if_pos held]
  exact ⟨u,later⟩

theorem paired {b p net s₁ s₂ i ptr len v r a abort f₁ f₂ xs ys vs ws t x y l h}
    (left : inspect b p ⟨net,s₁⟩ (call .secret i ptr len) v r a abort f₁ xs vs = some ((t,x),l))
    (right : inspect b p ⟨net,s₂⟩ (call .secret i ptr len) v r a abort f₂ ys ws = some ((t,y),h))
    (same : let blob := FileWrite.Slice.mk (ptr+24) (len-24)
       shape (readFields i.memory blob s₁ true) = shape (readFields i.memory blob s₂ true))
    (peer : SameResponse v) : x = y ∧ diagnostic x = diagnostic y :=
  HttpWatch.paired (accepted.mp left).1 (accepted.mp right).1 same peer

end HttpExchange
