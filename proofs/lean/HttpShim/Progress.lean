import HttpShim.Faults

namespace HttpShim
open HttpHost HttpWatch HttpExchange
open HttpBody (Tick received)
open KeyValue (valueCap)

/-- Project the wrapper return. No result is released to the caller at
    the inner return, or at any other strict prefix of the outer path. -/
def published (xs : List Nat) (view : View) :=
  if xs.getLast? = some 14 then some view else none

theorem pending (e view) {xs} (part : xs <+: Listing.outer e)
    (short : xs ≠ Listing.outer e) : published xs view = none := by
  obtain ⟨ys,eq⟩ := part
  cases ys with
  | nil => simp [short] at eq
  | cons y ys =>
    have no : 14 ∉ (Listing.outer e).dropLast := by
      by_cases h : e = .exports <;> simp [Listing.outer,h]
    rw [← eq,List.dropLast_append_of_ne_nil (by simp)] at no
    have missed : xs.getLast? ≠ some 14 :=
      fun hit => no (List.mem_append_left _ (List.mem_of_getLast? hit))
    exact if_neg missed

theorem published_once {pkg p g c v r fmt h outer inner t view}
    (ok : verify pkg p g c v r fmt h outer inner = some (t,view)) :
    published outer view = some view ∧
      (∀ xs, xs <+: outer → xs ≠ outer → published xs view = none) ∧
      (inner ≠ [] → published [0,1,2,5] view = none ∧ published [0,1,2,5,6] view = none) := by
  have e := (Prod.mk.inj (verified.mp ok).2.2).1
  rw [e]
  refine ⟨?_,fun _ sub ne => pending _ view sub ne,fun _ => ⟨rfl,rfl⟩⟩
  change published (Listing.outer _) view = _
  unfold Listing.outer
  split <;> rfl

theorem delivered {pkg p g c v r fmt a abort xs vs ws rs outer inner t view}
    (ok : verify pkg p g c v r fmt (.remote a abort xs vs ws rs) outer inner = some (t,view))
    (nonneg : 0 ≤ view.code) (ptr : c.input.bump ≤ c.input.memory.length)
    (low : c.input.bump < 2147483648) :
    let bs := returned view
    63 ∈ inner ∧ 68 ∈ inner ∧ received xs = bs ∧ view.code = KeyValue.pack c.input.bump bs.length ∧
    view.after.memory.take c.input.bump = c.input.memory.take c.input.bump ∧
    diagnostic view = none ∧
    ∃ q qs, prepare p g c = .pass q ∧ Authorized g.net q.url q.method ∧
      Route p g.net v bs 0 q qs ∧ qs.length ≤ 6 ∧ qs.length < t ∧
      HttpBody.Source a (subject p g v q abort) fmt xs ⟨bs,.eof⟩ := by
  have child := remote_iff.mp (verified.mp ok).2.1
  obtain ⟨_,eq,_,pack,old,diag,⟨q,qs,ready,route,fit,fast,space,src⟩,_⟩ :=
    HttpBody.delivered child nonneg ptr low
  have held : reserve (a.schedule t) = .held := by
    apply Classical.byContradiction
    intro h
    have err := (HttpBody.refused child h).2.2.2
    rw [err] at nonneg
    contradiction
  have good := HttpHost.success (s:=a.schedule t) ready held route fit fast space ptr low
  obtain ⟨_,_,_,_,fetch,copy⟩ := sound ok
  exact ⟨fetch.mpr ⟨_,ready⟩,copy.mpr (by rw [History.schedule,good.1]; rfl),eq,pack,old,diag,
    q,qs,ready,(granted ready).1,route,fit,fast,src⟩

theorem copy_fault {pkg p g c v r fmt a abort xs vs ws rs outer inner t view q bs qs}
    (ok : verify pkg p g c v r fmt (.remote a abort xs vs ws rs) outer inner = some (t,view))
    (ready : prepare p g c = .pass q) (held : reserve (a.schedule t) = .held)
    (route : Route p g.net v bs 0 q qs) (fit : qs.length ≤ 6) (fast : qs.length < t)
    (space : KeyValue.Space c.input r (c.input.bump + bs.length))
    (bump : r.canBump = true) (fault : r.canCopy = false) :
    68 ∈ inner ∧ view.code = -500 ∧ view.after.bump = c.input.bump + bs.length ∧
    (serve p g c v (a.schedule t) r).work = some ⟨qs,qs.length,some ⟨bs,.eof⟩,some (.pass bs)⟩ := by
  obtain ⟨work,stage,code,after⟩ := HttpHost.failed_copy (s:=a.schedule t)
    ready held route fit fast space bump fault
  obtain ⟨_,result,_,_,_,copy⟩ := sound ok
  rw [← result,History.schedule]
  exact ⟨copy.mpr (by rw [History.schedule,stage]; rfl),code,after,work⟩

theorem required {p g c v r a abort q bs qs pool ps}
    (ready : prepare p g c = .pass q)
    (admit : Admission.admit a = some pool) (held : reserve (a.schedule 0) = .held)
    (route : Route p g.net v bs 0 q qs) (fits : qs.length ≤ 6)
    (stable : ∀ u ∈ qs, p.parse u.url.absolute = some u.url)
    (space : KeyValue.Enough c.input r bs) (ptr : c.input.bump ≤ c.input.memory.length)
    (low : c.input.bump < 2147483648) (fmt : Format)
    (valid : HttpBody.Recover.recover valueCap [] ps = some ⟨bs,.eof⟩) :
    let j := subject p g v q abort
    let xs := HttpBody.decorate ps (HttpExchange.full j fmt 0 (timelyEvents j))
    ∃ vs ws outer inner view,
      verify canonical p g c v r fmt
        (.remote a abort xs vs ws (HttpBody.Listing.path .complete)) outer inner =
        some (qs.length+1,view) ∧ received xs = bs ∧ returned view = bs ∧ diagnostic view = none := by
  obtain ⟨vs,ws,view,ok,matched⟩ := HttpBody.required (abort:=abort)
    ready admit held route fits stable space ptr low fmt valid
  have eq : canonical.parent = HttpBody.canonical := HttpBody.Witness.same
  rw [← eq] at ok
  obtain ⟨outer,inner,h⟩ := complete (remote_iff.mpr ok)
  exact ⟨vs,ws,outer,inner,view,h,matched⟩

theorem continuation {pkg p g c v r fmt a abort xs ys vs ws rs outer inner t view q u w z}
    (ok : verify pkg p g c v r fmt (.remote a abort xs vs ws rs) outer inner = some (t,view))
    (ready : prepare p g c = .pass q) (held : reserve (a.schedule 0) = .held)
    (later : execution a (subject p g v q abort) fmt ((xs ++ ys).filterMap HttpBody.project) = some (u,w))
    (reader : HttpBody.trace (xs ++ ys) = some z) :
    ∃ more reads, verify pkg p g c v r fmt
      (.remote a abort (xs ++ ys) vs (ws ++ more) (rs ++ reads)) outer inner = some (t,view) ∧
      z.bytes = received xs ++ received ys := by
  obtain ⟨same,exec,paths⟩ := verified.mp ok
  obtain ⟨more,reads,extended,acc,_⟩ := HttpBody.continuation (remote_iff.mp exec)
    ready held later reader
  exact ⟨more,reads,verified.mpr ⟨same,remote_iff.mpr extended,paths⟩,acc⟩

end HttpShim
