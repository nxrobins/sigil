import SolverHost.Probe

namespace SolverHost.Controls
open HttpWatch.Probe (emit)
open Probe

def edits (p : Package) (g : HttpExchange.Listing.Graph)
    (set : HttpExchange.Listing.Graph → Listing.Code) : IO Nat := do
  let mut n := 0
  for row in g, i in List.range g.length do
    for alt in [row ++ [1],if row = [] then [0] else []] do
      if linked {p with code := set (g.set i alt)} then throw (IO.userError "graph")
      n := n + 1
  return n

def altered : Event → Event
  | .snapshot xs => .snapshot (xs ++ [0])
  | .parse xs => .parse (xs ++ [32])
  | .release .solver => .release .context
  | .setLimit n => .setLimit (n+1)
  | .authority b => .authority (!b)
  | .reply z => .reply (z+1)
  | _ => .reply 0

def changed (c : Call) (o : Observation) (e : Evidence) : IO Nat := do
  let check := matchesCall c 136 o allOn
  for event in e.actions, i in List.range e.actions.length do
    for xs in [e.actions.eraseIdx i,e.actions.set i (altered event),e.actions.take i] do
      if check {e with actions := xs} then throw (IO.userError "event")
  if check {e with blocks := {e.blocks with auth := []}} ||
     check {e with diagnostics := e.diagnostics ++ [deny]} ||
     check {e with actions := e.actions ++ [.reply 0]} ||
     check {e with remaining := 136} then throw (IO.userError "history")
  for a in [false,true] do
    for b in [false,true] do
      let f := Filter.mk a b
      let log := project f e.actions
      if log != (if a && b && c.grants == 0 then [deny] else []) then
        throw (IO.userError "diagnostic")
  return 3 * e.actions.length + 4

def controls (p : Package) : IO Unit := do
  let mut wrong := 0
  for j in List.range 16 do
    for g in [0,1,256] do
      for m in List.range 4 do
        let some (row,e) := sample p j g m | throw (IO.userError s!"guest {j} {g} {m}")
        emit row
        let b := e.blocks
        for xs in [b.fuel,b.auth,b.entry,b.text,b.bridge,b.core] do emit (xs.map Int.ofNat)
        emit (verdicts p j g m e)
        wrong := wrong + (← changed (input j g) (Probe.observed m) e)
  for c in [input 8 0,input 9 256,input 10 257] do
    for n in [0,1] do
      let e := expected c n allOn (route c .sat)
      let ok := decide (0 < n ∧ c.grants ≤ 256)
      if (verify p c n .sat allOn e).isSome != ok ||
         (invoke p.image c n .sat).isSome != ok then throw (IO.userError "entry")
  let img := p.image
  for bad in [{img with executable := []},{img with contract := HostEffects.installed},
      {img with entry := "z3__check"},{img with inner := []},DigestHost.template .sha256] do
    if linked {p with image := bad} || (invoke bad (input 8 1) 1 .sat).isSome then
      throw (IO.userError "image")
  if linked {p with parent := {p.parent with limits := []}} then throw (IO.userError "parent")
  for i in List.range 3 do
    if linked {p with limits := p.limits.set i 0} then throw (IO.userError "limit")
  let g := p.code
  let a ← edits p g.fuel (fun x => {g with fuel := x})
  let b ← edits p g.auth (fun x => {g with auth := x})
  let d ← edits p g.entry (fun x => {g with entry := x})
  let h ← edits p g.text (fun x => {g with text := x})
  let w ← edits p g.bridge (fun x => {g with bridge := x})
  let v ← edits p g.core (fun x => {g with core := x})
  emit [↑a,↑b,↑d,↑h,↑w,↑v,9,6,↑wrong]
  emit ((Listing.charge false).map Int.ofNat)

end SolverHost.Controls
