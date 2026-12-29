import HttpBody.Progress

namespace HttpBody
open HttpHost HttpWatch HttpExchange
open KeyValue (Bytes valueCap)

structure Package where
  parent : Bundle
  reader : HttpExchange.Listing.Graph
  cap : Nat

def canonical : Package := ⟨HttpExchange.Witness.subject,Listing.graph,valueCap⟩

def linked (pkg : Package) := HttpExchange.linked pkg.parent &&
  decide (pkg.reader = Listing.graph ∧ pkg.cap = valueCap)

theorem exact_package {pkg} : linked pkg = true ↔ pkg = canonical := by
  cases pkg
  simp [linked,canonical,HttpExchange.exact_bundle,HttpExchange.Witness.same]

def blocks (s : Cursor) := Listing.path (Listing.branch valueCap s)

/-- All observations, paths and the response stay private. The projection
    erases only the extra reads and checks the original exchange unchanged. -/
def verify (pkg : Package) (p : Parser) (g : Policy) (c : Call) (v : Peer)
    (r : KeyValue.Resource) (a : Admission) (abort : Bool) (fmt : Format)
    (xs : List Tick) (vs ws rs : List Nat) : Option (Nat × View) := do
  guard (linked pkg)
  let s ← trace xs
  guard (rs = blocks s)
  certify pkg.parent p g c v r a abort fmt (xs.filterMap project) vs ws

theorem verified {pkg p g c v r a abort fmt xs vs ws rs ans} :
    verify pkg p g c v r a abort fmt xs vs ws rs = some ans ↔
      pkg = canonical ∧ (∃ s, trace xs = some s ∧ rs = blocks s) ∧
      certify pkg.parent p g c v r a abort fmt (xs.filterMap project) vs ws = some ans := by
  simp [verify,guard,Option.bind_eq_bind,Option.bind_eq_some_iff,exact_package] <;> grind

theorem sound {pkg p g c v r a abort fmt xs vs ws rs n view}
    (ok : verify pkg p g c v r a abort fmt xs vs ws rs = some (n,view)) :
    pkg = canonical ∧ vs.getLast? = some 38 ∧
    (serve p g c v (a.schedule n) r).visible = view ∧
    ∃ q s, prepare p g c = .pass q ∧ trace xs = some s ∧
      received xs = s.bytes ∧ s.bytes.length ≤ valueCap+1 ∧ rs = blocks s ∧
      (rs = [] ∨ ∃ tail, rs = 0 :: tail ∧
        HttpExchange.Listing.walk pkg.reader 0 tail (Listing.endPc (Listing.branch valueCap s))) ∧
      (∀ b, began b s → Source a (subject p g v q abort) fmt xs b ∧
        view = applyAnswer c r (if (run p g.net v 6 0 q).beats < n then
          (outcome valueCap b).getD (.deny (-502)) else .deny (-502))) := by
  obtain ⟨rfl,⟨s,reader,rfl⟩,parent⟩ := verified.mp ok
  obtain ⟨_,last,result,q,t,ready,checked,_⟩ := HttpExchange.sound parent
  obtain ⟨_,bytes,size⟩ := exact_bytes reader
  refine ⟨rfl,last,result,q,s,ready,reader,bytes.symm,size,rfl,?_,?_⟩
  · rcases Listing.compiled (Listing.branch valueCap s) with h|⟨tail,h,k,_⟩
    · exact .inl h.2
    · exact .inr ⟨tail,h,k⟩
  · intro b started
    have mem := ((provenance (s:=.idle) trivial reader).1 started).resolve_left id
    exact response checked ready mem

theorem refused {pkg p g c v r a abort fmt xs vs ws rs n view}
    (ok : verify pkg p g c v r a abort fmt xs vs ws rs = some (n,view))
    (noWorker : reserve (a.schedule 0) ≠ .held) :
    xs = [] ∧ rs = [] ∧ n = 0 ∧ view = ⟨-502,c.input⟩ := by
  obtain ⟨_,⟨s,reader,rfl⟩,parent⟩ := verified.mp ok
  obtain ⟨_,_,_,_,h,_⟩ := HttpExchange.accepts.mp parent
  obtain ⟨empty,_,zero,err⟩ := blocked h noWorker
  cases xs with
  | nil => cases reader; exact ⟨rfl,rfl,zero,err⟩
  | cons x xs =>
    cases x with
    | outer a => simp [project] at empty
    | pull x => simp [trace,observe,check,move] at reader

theorem compared {pkg p g c v r a abort fmt xs vs ws rs policy view}
    (ok : HttpWatch.compare policy (verify pkg p g c v r a abort fmt xs vs ws rs) = some view) :
    policy = ⟨.allow,.allow,.allow,.allow,.allow⟩ ∧ pkg = canonical ∧
      ∃ n, (serve p g c v (a.schedule n) r).visible = view := by
  unfold HttpWatch.compare at ok
  split at ok
  · rename_i h
    obtain ⟨⟨n,w⟩,raw,rfl⟩ := Option.map_eq_some_iff.mp ok
    exact ⟨h,(sound raw).1,n,(sound raw).2.2.1⟩
  · contradiction

end HttpBody
