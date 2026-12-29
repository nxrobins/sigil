import HttpWatch.Service
import SourceShim.Witness

namespace HttpWatch
open HttpHost Listing

structure Package where
  parent : SourceShim.Package
  program : Graph

def canonical : Package := ⟨SourceShim.Witness.subject,graph⟩
def linked (b : Package) := SourceShim.linked b.parent && decide (b.program = graph)
def images (b : Package) := (SourceShim.joint b.parent).http

theorem exact_package {b} : linked b = true ↔ b = canonical := by
  cases b
  simp [linked,canonical,SourceShim.exact_package,SourceShim.Witness.same]

theorem checked {b} (ok : linked b = true) : check (images b) = true :=
  (SourceShim.inherited (Bool.and_eq_true_iff.mp ok).1).http

/-- These are private inputs to a research check. No payload or work
    history is a diagnostic. Preparation failure never enters this shim. -/
def inspect (b : Package) (p : Parser) (g : Policy) (c : Call) (v : Peer)
    (r : KeyValue.Resource) (a : Admission) (abort : Bool)
    (xs : List Event) (vs : List Nat) : Option (Nat × View) := do
  guard (linked b)
  let .pass q := prepare p g c | none
  let e ← resolve a (subject p g v q abort) xs
  let answer ← releaseAt b.program e vs
  return (e.received,applyAnswer c r answer)

theorem accepts {b p g c v r a abort xs vs t view} :
    inspect b p g c v r a abort xs vs = some (t,view) ↔
      linked b = true ∧ ∃ q e, prepare p g c = .pass q ∧
        resolve a (subject p g v q abort) xs = some e ∧
        vs = blocks e.mode ∧ t = e.received ∧ view = applyAnswer c r e.outcome := by
  by_cases h : linked b = true
  · have graphOk := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
    cases prep : prepare p g c with
    | deny => simp [inspect,h,prep,guard]
    | pass q =>
      simp [inspect,h,prep,guard,graphOk,Option.bind_eq_bind,Option.bind_eq_some_iff,
        delivered,and_assoc]
      grind
  · simp [inspect,h,guard]
    intro k
    contradiction

theorem sound {b p g c v r a abort xs vs t view}
    (ok : inspect b p g c v r a abort xs vs = some (t,view)) :
    check (images b) = true ∧ vs.getLast? = some 38 ∧ vs.length ≤ 81 ∧
    (serve p g c v (a.schedule t) r).visible = view := by
  obtain ⟨pkg,_,e,prep,exec,rfl,rfl,rfl⟩ := accepts.mp ok
  exact ⟨checked pkg,(final_block exec).1,(Listing.exact e.mode).2.2,visible prep exec r⟩

theorem guest {b p g k i ptr n v r a abort xs vs t view}
    (ok : inspect b p g (call k i ptr n) v r a abort xs vs = some (t,view)) :
    (invoke ((images b).image k) k i ptr n p g v (a.schedule t) r).map Receipt.visible =
      some view := by
  have h := sound ok
  rw [exact_result h.1,Option.map_some,h.2.2.2]

theorem required {b p g c v r a abort q bs qs pool}
    (linkedOk : linked b = true) (ready : prepare p g c = .pass q)
    (admit : Admission.admit a = some pool) (held : reserve (a.schedule 0) = .held)
    (route : Route p g.net v bs 0 q qs) (fits : qs.length ≤ 6)
    (space : KeyValue.Enough c.input r bs) (ptr : c.input.bump ≤ c.input.memory.length)
    (low : c.input.bump < 2147483648) :
    let j := subject p g v q abort
    ∃ vs view, inspect b p g c v r a abort (timelyEvents j) vs = some (qs.length+1,view) ∧
      returned view = bs ∧ diagnostic view = none := by
  let j := subject p g v q abort
  have actual : j.work = ⟨qs,qs.length,some ⟨bs,.eof⟩,some (.pass bs)⟩ :=
    HttpHost.required route fits
  obtain ⟨e,exec,answer,count⟩ := queued (j:=j) admit held (by rw [actual])
  have law : inspect b p g c v r a abort (timelyEvents j) (blocks e.mode) =
      some (qs.length+1,applyAnswer c r e.outcome) :=
    accepts.mpr ⟨linkedOk,q,e,ready,exec,rfl,by rw [count,actual],rfl⟩
  have success := HttpHost.success (s:=a.schedule (qs.length+1)) ready
    ((constant_slot ..).trans held) route fits (Nat.lt_succ_self _) space ptr low
  refine ⟨_,_,law,?_⟩
  rw [← (sound law).2.2.2]
  exact success.2.2.2.2.2.2.2

theorem denied {p g c code} (h : prepare p g c = .deny code)
    (b v r a abort xs vs) :
    inspect b p g c v r a abort xs vs = none ∧
    serve p g c v (a.schedule 0) r = reject c.input code := by
  refine ⟨?_,HttpHost.refused h ..⟩
  by_cases ok : linked b = true <;> simp [inspect,h,guard,ok]

end HttpWatch
