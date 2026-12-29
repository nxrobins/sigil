import DigestHost.Probe

namespace DigestHost.Controls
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
  | .compute k bs => .compute k (bs.dropLast ++ [(bs.getLast?.getD 0) + 1])
  | .trace (.exit name z n) => .trace (.exit name (z+1) n)
  | .reply z => .reply (z+1)
  | _ => .reply 0

def changed (p : Package) (c : Call) (m : Nat) (e : Evidence) : IO Nat := do
  let r := resource m
  let refuse := fun x => (verify p c r allOn x).isNone
  for event in e.actions, i in List.range e.actions.length do
    for xs in [e.actions.eraseIdx i,e.actions.set i (altered event),e.actions.take i] do
      if !refuse {e with actions := xs} then throw (IO.userError "event")
  if !refuse {e with blocks := {e.blocks with wrapper := []}} ||
     !refuse {e with diagnostics := e.diagnostics.dropLast} ||
     !refuse {e with actions := e.actions ++ [.reply 0]} then throw (IO.userError "history")
  for a in [false,true] do
    for b in [false,true] do
      for d in [false,true] do
        let f := Filter.mk a b d
        let log := project f e.actions
        if log != observable c f (m == 0 && (plan c matches .accepted _)) then
          throw (IO.userError "trace")
  return 3 * e.actions.length + 3

def controls (p : Package) : IO Unit := do
  let mut wrong := 0
  for k in [Kind.sha256,Kind.sha512], i in List.range 2 do
    for j in List.range 28 do
      for m in List.range 4 do
        let some (row,e) := sample p i j m | throw (IO.userError s!"guest {i} {j} {m}")
        emit row
        let b := e.blocks
        for xs in [b.dispatch,b.wrapper,b.runner,b.inner,b.output] do
          emit (xs.map Int.ofNat)
        wrong := wrong + (← changed p (input k j) m e)
    let c := input k 3
    let bad := {c with input := {c.input with bump := 2147483648}}
    let other := if i = 0 then Kind.sha512 else .sha256
    if (verify p bad {} allOn (expected bad {} allOn (plan bad))).isSome ||
       (invoke (template k) k bad.input 1 3 {}).isSome ||
       (invoke (template other) k c.input 1 3 {}).isSome then throw (IO.userError "ABI")
    let img := p.suite.image k
    for x in [{img with executable := []},{img with contract := HostEffects.installed},
        {img with entry := ""},{img with inner := []},template other] do
      let s := if i = 0 then {p.suite with short := x} else {p.suite with long := x}
      if linked {p with suite := s} then throw (IO.userError "image")
  if linked {p with parent := {p.parent with inner := []}} then throw (IO.userError "parent")
  for i in List.range 2 do
    if linked {p with limits := p.limits.set i 0} then throw (IO.userError "limit")
  let g := p.code
  let a ← edits p g.dispatch (fun x => {g with dispatch := x})
  let b ← edits p g.wrapper (fun x => {g with wrapper := x})
  let d ← edits p g.runner (fun x => {g with runner := x})
  let h ← edits p g.inner (fun x => {g with inner := x})
  let w ← edits p g.output (fun x => {g with output := x})
  emit [↑a,↑b,↑d,↑h,↑w,13,6,↑wrong]

end DigestHost.Controls
