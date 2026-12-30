import HttpExchange.Traversal

namespace HttpExchange
open HttpHost HttpWatch

structure Bundle where
  parent : Package
  fetch : Listing.Graph

def canonical : Bundle := ⟨HttpWatch.Witness.subject,Listing.graph⟩
def linked (b : Bundle) := HttpWatch.linked b.parent && decide (b.fetch = Listing.graph)

theorem exact_bundle {b} : linked b = true ↔ b = canonical := by
  cases b
  simp [linked,canonical,exact_package,HttpWatch.Witness.same]

/-- Offline only. The caller listing, worker listing, transferred bytes
    and responses are private. No application receives this evidence. -/
def certify (b : Bundle) (p : Parser) (g : Policy) (c : Call) (v : Peer)
    (r : KeyValue.Resource) (a : Admission) (abort : Bool) (fmt : Format)
    (xs : List Action) (caller worker : List Nat) : Option (Nat × View) := do
  guard (linked b)
  let .pass q := prepare p g c | none
  let (answer,t) ← inspect b.parent p g c v r a abort fmt xs caller
  guard (worker = Listing.path (subject p g v q abort) t)
  return answer

theorem accepts {b p g c v r a abort fmt xs vs ws ans} :
    certify b p g c v r a abort fmt xs vs ws = some ans ↔
    b = canonical ∧ ∃ q t, prepare p g c = .pass q ∧
      inspect b.parent p g c v r a abort fmt xs vs = some (ans,t) ∧
      ws = Listing.path (subject p g v q abort) t := by
  cases prep : prepare p g c <;>
    simp [certify,prep,guard,Option.bind_eq_bind,Option.bind_eq_some_iff,exact_bundle] <;> grind

theorem safe_trace {b p g c v r a abort fmt xs vs n view t q}
    (ok : inspect b p g c v r a abort fmt xs vs = some ((n,view),t))
    (prep : prepare p g c = .pass q) : t.Safe (subject p g v q abort) fmt := by
  by_cases h : reserve (a.schedule 0) = .held
  · obtain ⟨_,e⟩ := issued ok prep h
    exact (consistent e).2.2
  · rw [(blocked ok h).2.1]
    exact ⟨initial ..,List.nil_prefix⟩

theorem sound {b p g c v r a abort fmt xs vs ws n view}
    (ok : certify b p g c v r a abort fmt xs vs ws = some (n,view)) :
    b = canonical ∧ vs.getLast? = some 38 ∧
    (serve p g c v (a.schedule n) r).visible = view ∧
    ∃ q t, let j := subject p g v q abort
           prepare p g c = .pass q ∧
           inspect b.parent p g c v r a abort fmt xs vs = some ((n,view),t) ∧
           t.Safe j fmt ∧ t.requests.length ≤ 6 ∧
           ((ws = [] ∧ t.requests = []) ∨ ∃ tail, ws = 0 :: tail ∧
             Listing.walk b.fetch 0 tail (Listing.destination j t)) ∧
           (∀ f u, t.member f → f.endpoint = some u →
             u = f.intended ∧ p.parse u.url.absolute = some u.url ∧ AtUse j u ∧
             f.observed <+: f.sent ∧ f.sent <+: fmt f.index u) := by
  obtain ⟨rfl,q,t,prep,h,rfl⟩ := accepts.mp ok
  have safe := safe_trace h prep
  have prior := HttpWatch.sound (accepted.mp h).1
  exact ⟨rfl,prior.2.1,prior.2.2.2,q,t,prep,h,safe,bounded safe,Listing.audit safe,
    fun _ _ m e => destination prep safe m e⟩

theorem continuation {b p g c v r a abort fmt xs ys vs ws n view q u w}
    (ok : certify b p g c v r a abort fmt xs vs ws = some (n,view))
    (ready : prepare p g c = .pass q)
    (held : reserve (a.schedule 0) = .held)
    (later : execution a (subject p g v q abort) fmt (xs ++ ys) = some (u,w)) :
    ∃ newPath, certify b p g c v r a abort fmt (xs ++ ys) vs newPath = some (n,view) ∧
      ∃ t, inspect b.parent p g c v r a abort fmt xs vs = some ((n,view),t) ∧
        Ledger t w ys ∧ w.Safe (subject p g v q abort) fmt ∧ u.pool.Safe := by
  obtain ⟨identity,_,t,prep,h,_⟩ := accepts.mp ok
  rw [ready] at prep
  cases prep
  obtain ⟨result,safe,count,log⟩ := detached h ready held later
  exact ⟨_,accepts.mpr ⟨identity,q,w,ready,result,rfl⟩,t,h,log,safe,count⟩

theorem required {p g c v r a abort q bs qs pool}
    (ready : prepare p g c = .pass q)
    (admit : Admission.admit a = some pool) (held : reserve (a.schedule 0) = .held)
    (route : Route p g.net v bs 0 q qs) (fits : qs.length ≤ 6)
    (stable : ∀ u ∈ qs, p.parse u.url.absolute = some u.url)
    (space : KeyValue.Enough c.input r bs) (ptr : c.input.bump ≤ c.input.memory.length)
    (low : c.input.bump < 2147483648) (fmt : Format) :
    let j := subject p g v q abort
    let xs := full j fmt 0 (timelyEvents j)
    ∃ vs ws view, certify canonical p g c v r a abort fmt xs vs ws = some (qs.length+1,view) ∧
      returned view = bs ∧ diagnostic view = none := by
  obtain ⟨vs,view,t,h,_,_,ret,d⟩ := progress (abort:=abort)
    HttpWatch.Witness.accepted ready admit held route fits stable space ptr low fmt
  exact ⟨vs,_,view,accepts.mpr ⟨rfl,q,t,ready,h,rfl⟩,ret,d⟩

theorem compared {b p g c v r a abort fmt xs vs ws policy view}
    (ok : HttpWatch.compare policy (certify b p g c v r a abort fmt xs vs ws) = some view) :
    policy = ⟨.allow,.allow,.allow,.allow,.allow⟩ ∧ b = canonical ∧
    vs.getLast? = some 38 ∧ ∃ n, (serve p g c v (a.schedule n) r).visible = view := by
  unfold HttpWatch.compare at ok
  split at ok
  · rename_i h
    obtain ⟨⟨n,w⟩,raw,rfl⟩ := Option.map_eq_some_iff.mp ok
    have a := sound raw
    exact ⟨h,a.1,a.2.1,n,a.2.2.1⟩
  · contradiction

end HttpExchange
