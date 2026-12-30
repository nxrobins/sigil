import HttpWatch.Contract

namespace HttpWatch
open HttpHost

theorem inherited {b} (ok : linked b = true) :
    Meets (images b) ∧ Required (images b) ∧ PrivateView (images b) ∧ Origin (images b) :=
  ⟨HttpHost.sound (checked ok),sufficient (checked ok),confidential (checked ok),origin (checked ok)⟩

/-- Covers all histories with a timely terminal signal. A timeout
    before Done does not satisfy the service premise. -/
theorem success {b p g c v r a abort xs vs t view q bs qs}
    (ok : inspect b p g c v r a abort xs vs = some (t,view))
    (ready : prepare p g c = .pass q) (held : reserve (a.schedule 0) = .held)
    (route : Route p g.net v bs 0 q qs) (fits : qs.length ≤ 6) (prompt : qs.length < t)
    (space : KeyValue.Enough c.input r bs) (ptr : c.input.bump ≤ c.input.memory.length)
    (low : c.input.bump < 2147483648) :
    returned view = bs ∧ diagnostic view = none := by
  rw [← (sound ok).2.2.2]
  have good := HttpHost.success (s:=a.schedule t) ready
    ((constant_slot ..).trans held) route fits prompt space ptr low
  exact good.2.2.2.2.2.2.2

theorem timeout_view {b p g c v r a abort xs vs t view q}
    (ok : inspect b p g c v r a abort xs vs = some (t,view))
    (ready : prepare p g c = .pass q)
    (missing : t ≤ (run p g.net v 6 0 q).beats ∨ (run p g.net v 6 0 q).done = none) :
    view = ⟨-502,c.input⟩ := by
  rw [← (sound ok).2.2.2]
  by_cases h : reserve (a.schedule t) = .held
  · have worker := (HttpHost.worker (c:=c) (p:=p) (g:=g) (v:=v) (s:=a.schedule t) (r:=r) (w:=run p g.net v 6 0 q)).mpr ⟨h,q,ready,rfl⟩
    rw [detached worker missing]
  · simp [serve,ready,h,reject]

/-- Only the public guest view and numeric diagnostic are compared.
    The private tasks and the schedules themselves may differ. -/
theorem paired {b p net s₁ s₂ i ptr len v r a abort xs ys vs ws t x y}
    (left : inspect b p ⟨net,s₁⟩ (call .secret i ptr len) v r a abort xs vs = some (t,x))
    (right : inspect b p ⟨net,s₂⟩ (call .secret i ptr len) v r a abort ys ws = some (t,y))
    (same : let blob := FileWrite.Slice.mk (ptr+24) (len-24)
       shape (readFields i.memory blob s₁ true) = shape (readFields i.memory blob s₂ true))
    (peer : SameResponse v) :
    x = y ∧ diagnostic x = diagnostic y := by
  have eq := (inherited (accepts.mp left).1).2.2.1 p net s₁ s₂ i ptr len v (a.schedule t) r same peer
  simp only [guest left,guest right,Option.some.injEq,Option.map_some] at eq
  exact eq

inductive DecisionState where
  | pending | refuse | allow
  deriving DecidableEq

structure Review where
  destination : DecisionState := .pending
  fields : DecisionState := .pending
  lateEffects : DecisionState := .pending
  diagnostics : DecisionState := .pending
  availability : DecisionState := .pending
  deriving DecidableEq

def compare (review : Review) (x : Option (Nat × View)) : Option View :=
  if review = ⟨.allow,.allow,.allow,.allow,.allow⟩ then x.map Prod.snd else none

theorem pending (x) : compare {} x = none := by rfl

theorem compared {b p g c v r a abort xs vs policy view}
    (ok : compare policy (inspect b p g c v r a abort xs vs) = some view) :
    policy = ⟨.allow,.allow,.allow,.allow,.allow⟩ ∧
    vs.getLast? = some 38 ∧ ∃ t, (serve p g c v (a.schedule t) r).visible = view := by
  unfold compare at ok
  split at ok
  · rename_i h
    obtain ⟨⟨t,w⟩,raw,rfl⟩ := Option.map_eq_some_iff.mp ok
    exact ⟨h,(sound raw).2.1,t,(sound raw).2.2.2⟩
  · contradiction

end HttpWatch
