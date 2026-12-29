import HttpExchange.Delivery

namespace HttpExchange
open HttpWatch HttpHost

theorem progress {b p g c v r a abort q bs qs pool}
    (linkedOk : linked b = true) (ready : prepare p g c = .pass q)
    (admit : Admission.admit a = some pool) (held : reserve (a.schedule 0) = .held)
    (route : Route p g.net v bs 0 q qs) (fits : qs.length ≤ 6)
    (canonical : ∀ u ∈ qs, p.parse u.url.absolute = some u.url)
    (space : KeyValue.Enough c.input r bs) (ptr : c.input.bump ≤ c.input.memory.length)
    (low : c.input.bump < 2147483648) (fmt : Format) :
    let j := subject p g v q abort
    let xs := full j fmt 0 (timelyEvents j)
    ∃ vs view t, inspect b p g c v r a abort fmt xs vs = some ((qs.length+1,view),t) ∧
      t.live = none ∧ t.requests = qs ∧ returned view = bs ∧ diagnostic view = none := by
  intro j xs
  have w : j.work = ⟨qs,qs.length,some ⟨bs,.eof⟩,some (.pass bs)⟩ :=
    HttpHost.required route fits
  have done : j.work.done = some (.pass bs) := by rw [w]
  have raw := HttpWatch.progress j a.ticket pool done
  have log : j.actions.filterMap request = qs := by
    rw [show j.actions.filterMap request = j.work.requests from (sender ..).2.1,w]
  have casesQ : (timelyEvents j).filterMap report = qs := by
    have h := worker_log raw
    simpa [log] using h.symm
  have good : Possible j 0 ((timelyEvents j).filterMap report) := by
    rw [casesQ]
    exact route_possible route canonical
  obtain ⟨finished,steps⟩ := lifted (fmt:=fmt) (closed:=[]) rfl good
  have selected : xs.filterMap erase = timelyEvents j := erased ..
  have result := (executed (xs:=xs) (s:=⟨pool,j.actions,.closed j.work.beats (.done (.pass bs))⟩)).mpr ⟨pool,admit,held,by rw [selected];exact raw,steps⟩
  obtain ⟨vs,view,h,ret,diag⟩ := HttpWatch.required (abort:=abort)
    linkedOk ready admit held route fits space ptr low
  refine ⟨vs,view,⟨finished,none⟩,accepted.mpr ⟨by rw [selected];exact h,q,ready,?_⟩,
    rfl,(consistent result).2.1.trans log,ret,diag⟩
  rw [if_pos held]
  exact ⟨_,result⟩

theorem successful {b p g c v r a abort q bs qs fmt xs vs t view evidence}
    (ok : inspect b p g c v r a abort fmt xs vs = some ((t,view),evidence))
    (ready : prepare p g c = .pass q) (held : reserve (a.schedule 0) = .held)
    (route : Route p g.net v bs 0 q qs) (fits : qs.length ≤ 6) (prompt : qs.length < t)
    (space : KeyValue.Enough c.input r bs) (ptr : c.input.bump ≤ c.input.memory.length)
    (low : c.input.bump < 2147483648) :
    returned view = bs ∧ diagnostic view = none :=
  HttpWatch.success (accepted.mp ok).1 ready held route fits prompt space ptr low

theorem timeout {b p g c v r a abort q fmt xs vs t view evidence}
    (ok : inspect b p g c v r a abort fmt xs vs = some ((t,view),evidence))
    (ready : prepare p g c = .pass q)
    (missing : t ≤ (run p g.net v 6 0 q).beats ∨ (run p g.net v 6 0 q).done = none) :
    view = ⟨-502,c.input⟩ :=
  HttpWatch.timeout_view (accepted.mp ok).1 ready missing

theorem deny {p g c code} (h : prepare p g c = .deny code)
    (b v r a abort fmt xs vs) :
    inspect b p g c v r a abort fmt xs vs = none ∧
    serve p g c v (a.schedule 0) r = reject c.input code :=
  ⟨by simp [inspect,h],HttpHost.refused h ..⟩

end HttpExchange
