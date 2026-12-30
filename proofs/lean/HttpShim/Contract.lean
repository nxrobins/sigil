import HttpShim.Order

namespace HttpShim
open HttpHost HttpWatch HttpExchange
open HttpBody (Tick)

structure Package where
  parent : HttpBody.Package
  runner : HttpExchange.Listing.Graph
  inner : HttpExchange.Listing.Graph
  limits : List Nat

def canonical : Package :=
  ⟨HttpBody.Witness.subject,Listing.runner,Listing.graph,[FileWrite.pathCap,FileWrite.bodyCap,8192]⟩

def linked (pkg : Package) :=
  HttpBody.linked pkg.parent && decide (pkg.runner = Listing.runner ∧
    pkg.inner = Listing.graph ∧ pkg.limits = [65536,5242880,8192])

theorem exact_package {pkg} : linked pkg = true ↔ pkg = canonical := by
  cases pkg
  simp [linked,canonical,HttpBody.exact_package,HttpBody.Witness.same,FileWrite.pathCap,FileWrite.bodyCap]

def images (pkg : Package) := HttpWatch.images pkg.parent.parent.parent

theorem inherited {pkg} (ok : linked pkg = true) : HttpHost.check (images pkg) = true :=
  HttpWatch.checked (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp ok).1).1).1

/-- A fetch is distinct from no fetch, even when the slot is refused
    and there are no worker events. No admission trace is consumed on
    a preparation error. All of these observations remain private. -/
inductive History where
  | localError
  | remote (a : Admission) (abort : Bool) (xs : List Tick)
      (caller worker reader : List Nat)

def History.schedule (h : History) (t : Nat) : Schedule :=
  match h with
  | .localError => ⟨0,false,0⟩
  | .remote a .. => a.schedule t

def select (d : Decision Request) (h : History)
    (next : Admission → Bool → List Tick → List Nat → List Nat → List Nat → Option (Nat × View))
    (i : KeyValue.Input) : Option (Nat × View) :=
  match d,h with
  | .deny e,.localError => some (0,⟨e,i⟩)
  | .pass _,.remote a abort xs vs ws rs => next a abort xs vs ws rs
  | _,_ => none

def dispatch (pkg : Package) (p : Parser) (g : Policy) (c : Call) (v : Peer)
    (r : KeyValue.Resource) (fmt : Format) (h : History) : Option (Nat × View) :=
  select (plan p g c).2 h
    (fun a abort => HttpBody.verify pkg.parent p g c v r a abort fmt) c.input

def route (p g c v r) (h : History) (t : Nat) :=
  let receipt := serve p g c v (h.schedule t) r
  (Listing.outer (plan p g c).1,path p g c receipt.delivery.isSome)

def verify (pkg : Package) (p : Parser) (g : Policy) (c : Call) (v : Peer)
    (r : KeyValue.Resource) (fmt : Format) (h : History) (outer inner : List Nat) :
    Option (Nat × View) := do
  guard (linked pkg)
  let pair ← dispatch pkg p g c v r fmt h
  guard ((outer,inner) = route p g c v r h pair.1)
  return pair

theorem verified {pkg p g c v r fmt h outer inner t view} :
    verify pkg p g c v r fmt h outer inner = some (t,view) ↔
    pkg = canonical ∧ dispatch pkg p g c v r fmt h = some (t,view) ∧
      (outer,inner) = route p g c v r h t := by
  simp [verify,guard,Option.bind_eq_bind,Option.bind_eq_some_iff,exact_package] <;> grind

theorem local_only {pkg p g c v r fmt t view} :
    dispatch pkg p g c v r fmt .localError = some (t,view) ↔
      t = 0 ∧ prepare p g c = .deny view.code ∧ view.after = c.input := by
  cases view
  unfold dispatch
  rw [agrees]
  cases prepare p g c <;> simp [select,eq_comm,and_comm]

theorem remote_iff {pkg p g c v r fmt a abort xs vs ws rs t view} :
    dispatch pkg p g c v r fmt (.remote a abort xs vs ws rs) = some (t,view) ↔
      HttpBody.verify pkg.parent p g c v r a abort fmt xs vs ws rs = some (t,view) := by
  unfold dispatch
  rw [agrees]
  cases eq : prepare p g c with
  | pass => rfl
  | deny =>
    constructor
    · intro h; contradiction
    · intro ok
      obtain ⟨_,_,_,_,_,e,_⟩ := HttpBody.sound ok
      rw [eq] at e
      contradiction

theorem visible {pkg p g c v r fmt h t view}
    (ok : dispatch pkg p g c v r fmt h = some (t,view)) :
    (serve p g c v (h.schedule t) r).visible = view := by
  cases h with
  | localError =>
    obtain ⟨_,d,h⟩ := local_only.mp ok
    rw [HttpHost.refused d]
    cases view; simp_all [reject]
  | remote => exact (HttpBody.sound (remote_iff.mp ok)).2.2.1

theorem complete {p g c v r fmt h t view}
    (ok : dispatch canonical p g c v r fmt h = some (t,view)) :
    ∃ outer inner, verify canonical p g c v r fmt h outer inner = some (t,view) :=
  ⟨_,_,verified.mpr ⟨rfl,ok,rfl⟩⟩

theorem guest {pkg p g k i ptr n v r fmt h outer inner t view}
    (ok : verify pkg p g (call k i ptr n) v r fmt h outer inner = some (t,view)) :
    (invoke ((images pkg).image k) k i ptr n p g v (h.schedule t) r).map Receipt.visible =
      some view := by
  obtain ⟨eq,result,_⟩ := verified.mp ok
  rw [exact_result (inherited (exact_package.mpr eq)),Option.map_some,visible result]

end HttpShim
