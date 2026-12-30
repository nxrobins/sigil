import DirectoryHost.Listing

namespace DirectoryHost
open KeyValue (Input Resource)
open HttpExchange.Listing (Graph walk)

structure Package where
  parent : HttpShim.Package
  image : FileWrite.Image
  runner : Graph
  inner : Graph
  limits : List Nat

def canonical : Package := ⟨HttpShim.Witness.subject,template,Listing.runner,Listing.graph,
  [FileWrite.pathCap,FileWrite.bodyCap,FileWrite.bodyCap]⟩

def linked (pkg : Package) :=
  HttpShim.linked pkg.parent && decide (pkg.image = template ∧ pkg.runner = Listing.runner ∧
    pkg.inner = Listing.graph ∧ pkg.limits = [65536,5242880,5242880])

theorem exact_package {pkg} : linked pkg = true ↔ pkg = canonical := by
  cases pkg
  simp [canonical,linked,HttpShim.exact_package,HttpShim.Witness.same,FileWrite.pathCap,FileWrite.bodyCap]

/-- The history is supplied independently of the candidate route. Equality
    includes handle lifetime, order, termination, drop, transfer and reply. -/
structure Evidence where
  caller : List Nat
  blocks : List Nat
  events : List Event
  deriving DecidableEq, Repr

def expected (c : Call) (r : Resource) (d : Route) : Evidence := ⟨Listing.outer d,Listing.inner d,history c r d⟩

def verify (pkg : Package) (w : World) (c : Call) (a : Attempt) (r : Resource)
    (proof : Evidence) : Option (Route × View) := do
  guard (linked pkg)
  let d ← run w c a
  guard (proof = expected c r d)
  return (d,result c.input r d)

def invoke (img : FileWrite.Image) (w : World) (i : Input) (p n : Int32)
    (a : Attempt) (r : Resource) : Option View := do
  guard (img = template)
  let (arg,g) ← arguments p n
  let d ← run w ⟨i,arg⟩ a
  let v := result i r d
  let reply ← FileWrite.returned g v.value
  return {v with value := reply}

variable {pkg : Package} {w : World} {c : Call} {a : Attempt} {r : Resource}
  {d : Route} {v : View} {e : Evidence}

theorem verified : verify pkg w c a r e = some (d,v) ↔
    pkg = canonical ∧ run w c a = some d ∧ e = expected c r d ∧ v = result c.input r d := by
  by_cases ok : linked pkg = true
  · have eq := exact_package.mp ok
    cases hit : run w c a with
    | none => simp [verify,guard,failure,ok,hit]
    | some k =>
      by_cases same : e = expected c r k
      · simp [verify,guard,failure,ok,hit,same]; grind
      · simp [verify,guard,failure,ok,hit,same]; grind
  · simp [verify,guard,failure,ok,mt exact_package.mpr ok]

theorem complete (hit : run w c a = some d) :
    verify canonical w c a r (expected c r d) = some (d,result c.input r d) :=
  verified.mpr ⟨rfl,hit,rfl,rfl⟩

theorem guest (h : verify pkg w c a r e = some (d,v)) :
    invoke pkg.image w c.input c.arg.ptr c.arg.len a r = some v := by
  obtain ⟨rfl,hit,_,rfl⟩ := verified.mp h
  obtain ⟨g,eq,ret⟩ := stack c.arg.ptr c.arg.len
  simp [invoke,canonical,guard,eq,hit,ret]

theorem sound (h : verify pkg w c a r e = some (d,v)) :
    (∃ xs, e.caller = 0::xs ∧ walk pkg.runner 0 xs 14) ∧
    (e.blocks = [] ∧ d = .exports ∨ ∃ xs, e.blocks = 0::xs ∧ walk pkg.inner 0 xs 82) ∧
    e.blocks.count 42 = (entries e.events).length ∧ 22 ∉ e.blocks ∧
    (60 ∈ e.blocks ↔ ∃ q b, d = .allowed q (.opened b) ∧ b.eof = true ∧
      (render b.names).length ≤ FileWrite.bodyCap) ∧
    e.events = pending c r d ++ [.reply v.value] ∧
    ∀ n, Event.reply n ∉ pending c r d := by
  obtain ⟨rfl,_,rfl,rfl⟩ := verified.mp h
  obtain ⟨cnt,branch,store⟩ := Listing.reads d
  exact ⟨Listing.caller d,Listing.compiled d,cnt.trans (congrArg List.length (counted c r d)).symm,
    branch,store,rfl,before c r d⟩

end DirectoryHost
