import HttpExchange.Safety

namespace HttpExchange
open HttpWatch HttpHost

def execution (a : Admission) (j : Job) (fmt : Format) (xs : List Action) :
    Option (State × Tape) := do
  let pool ← a.admit
  guard (reserve (a.schedule 0) = .held)
  let s ← replay j a.ticket ⟨pool,[],.starting⟩ (xs.filterMap erase)
  let t ← scan j fmt {} xs
  return (s,t)

theorem executed {a j fmt xs s t} : execution a j fmt xs = some (s,t) ↔
    ∃ pool, a.admit = some pool ∧ reserve (a.schedule 0) = .held ∧
      replay j a.ticket ⟨pool,[],.starting⟩ (xs.filterMap erase) = some s ∧
      scan j fmt {} xs = some t := by
  simp [execution,guard,Option.bind_eq_bind,Option.bind_eq_some_iff]

theorem consistent {a j fmt xs s t} (ok : execution a j fmt xs = some (s,t)) :
    s.Valid j a.ticket ∧ t.requests = s.worker.filterMap request ∧ t.Safe j fmt := by
  obtain ⟨p,admit,held,h,r⟩ := executed.mp ok
  have good := invariant (active admit held j) h
  have eq : t.requests = s.worker.filterMap request := by
    rw [requests r,worker_log h]
    rfl
  refine ⟨good,eq,preserved (initial ..) r,?_⟩
  rw [eq,← (transcript j).2]
  exact sub_map request good.2.2.1

theorem every_cut {a j fmt xs ys s t}
    (ok : execution a j fmt (xs ++ ys) = some (s,t)) :
    ∃ u w, execution a j fmt xs = some (u,w) ∧
      replay j a.ticket u (ys.filterMap erase) = some s ∧ scan j fmt w ys = some t ∧
      u.Valid j a.ticket ∧ w.Safe j fmt ∧ Ledger w t ys := by
  obtain ⟨pool,h,held,r,steps⟩ := executed.mp ok
  rw [List.filterMap_append] at r
  obtain ⟨u,hx,valid,hy⟩ := cut (active h held j) r
  obtain ⟨w,left,right⟩ := split_scan steps
  have prior := executed.mpr ⟨pool,h,held,hx,left⟩
  exact ⟨u,w,prior,hy,right,valid,(consistent prior).2.2,ledger right⟩

theorem after {a j fmt xs ys s t u w}
    (start : execution a j fmt xs = some (s,t))
    (endOk : execution a j fmt (xs ++ ys) = some (u,w)) :
    replay j a.ticket s (ys.filterMap erase) = some u ∧
    scan j fmt t ys = some w ∧ Ledger t w ys := by
  obtain ⟨_,_,first,h,k,_,_,l⟩ := every_cut endOk
  rw [start] at first
  cases first
  exact ⟨h,k,l⟩

/-- A refusal before start admits no observations, including erased ones. -/
def inspect (b : Package) (p : Parser) (g : Policy) (c : Call) (v : Peer)
    (r : KeyValue.Resource) (a : Admission) (abort : Bool) (fmt : Format)
    (xs : List Action) (vs : List Nat) : Option ((Nat × View) × Tape) := do
  let .pass q := prepare p g c | none
  let ans ← HttpWatch.inspect b p g c v r a abort (xs.filterMap erase) vs
  if reserve (a.schedule 0) = .held then
    let (_,t) ← execution a (subject p g v q abort) fmt xs
    return (ans,t)
  else
    guard (xs = [])
    return (ans,{})

theorem accepted {b p g c v r a abort fmt xs vs ans t} :
    inspect b p g c v r a abort fmt xs vs = some (ans,t) ↔
    HttpWatch.inspect b p g c v r a abort (xs.filterMap erase) vs = some ans ∧
      ∃ q, prepare p g c = .pass q ∧
        (if reserve (a.schedule 0) = .held then
          ∃ u, execution a (subject p g v q abort) fmt xs = some (u,t)
        else xs = [] ∧ t = {}) := by
  unfold inspect
  cases h : prepare p g c with
  | deny e => simp
  | pass q =>
    by_cases held : reserve (a.schedule 0) = .held <;>
      simp [Option.bind_eq_bind,Option.bind_eq_some_iff,held,guard] <;> grind

theorem blocked {b p g c v r a abort fmt xs vs n view t}
    (ok : inspect b p g c v r a abort fmt xs vs = some ((n,view),t))
    (cap : reserve (a.schedule 0) ≠ .held) :
    xs = [] ∧ t = {} ∧ n = 0 ∧ view = ⟨-502,c.input⟩ := by
  obtain ⟨h,_,_,trace⟩ := accepted.mp ok
  rw [if_neg cap] at trace
  obtain ⟨_,_,e,_,result,_,rfl,rfl⟩ := accepts.mp h
  obtain ⟨_,out,zero,_⟩ := fail_closed result cap
  exact ⟨trace.1,trace.2,zero,by simp [out,applyAnswer]⟩

theorem guest {b p g k i ptr n v r a abort fmt xs vs t view record}
    (ok : inspect b p g (call k i ptr n) v r a abort fmt xs vs = some ((t,view),record)) :
    check (images b) = true ∧ vs.getLast? = some 38 ∧
    (invoke ((images b).image k) k i ptr n p g v (a.schedule t) r).map Receipt.visible =
      some view := by
  have h := (accepted.mp ok).1
  exact ⟨(HttpWatch.sound h).1,(HttpWatch.sound h).2.1,HttpWatch.guest h⟩

end HttpExchange
