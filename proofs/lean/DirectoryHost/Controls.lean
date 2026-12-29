import DirectoryHost.Probe

namespace DirectoryHost.Controls
open Probe
open HttpWatch.Probe (emit)

def edits (b : Package) (runner : Bool) : IO Nat := do
  let g := if runner then b.runner else b.inner
  let mut count := 0
  for row in g, i in List.range g.length do
    for alt in [row ++ [1],if row = [] then [0] else []] do
      let changed := g.set i alt
      let wrong := if runner then {b with runner := changed} else {b with inner := changed}
      if linked wrong then throw (IO.userError "graph")
      count := count + 1
  return count

def altered : Event → Event
  | .entry h n => .entry {h with generation := h.generation + 1} n
  | .terminal h done => .terminal h (!done)
  | .release h => .release {h with key := h.key + 1}
  | .reply v => .reply (v+1)
  | _ => .reply 0

def changed (p : Package) (k m : Nat) (e : Evidence) : IO Nat := do
  let refuse := fun x => (verify p (world k) (input k) (attempt k) (resource m) x).isNone
  for event in e.events, i in List.range e.events.length do
    for xs in [e.events.eraseIdx i,e.events.set i (altered event),e.events.take i] do
      if !refuse {e with events := xs} then throw (IO.userError "event")
  if !refuse {e with caller := e.caller.dropLast} ||
     !refuse {e with blocks := e.blocks ++ [22]} ||
     !refuse {e with events := e.events ++ [.reply 0]} then throw (IO.userError "history")
  return 3 * e.events.length + 3

def controls (p : Package) : IO Unit := do
  let mut wrong := 0
  for k in List.range 30 do
    for m in List.range 4 do
      let some (row,e) := sample p k m | throw (IO.userError s!"guest {k} {m}")
      emit row
      emit (e.caller.map Int.ofNat)
      emit (e.blocks.map Int.ofNat)
      wrong := wrong + (← changed p k m e)
  let first ← edits p true
  let second ← edits p false
  if linked {p with parent := {p.parent with inner := []}} then throw (IO.userError "parent")
  for i in List.range 3 do
    if linked {p with limits := p.limits.set i 0} then throw (IO.userError "limit")
  for image in [{p.image with contract := HostEffects.installed},{p.image with entry := ""},
      {p.image with executable := HttpHost.outer .get},{p.image with inner := []}] do
    if linked {p with image} then throw (IO.userError "image")
  let b : Batch := ⟨⟨2,19⟩,names 12,true⟩
  for bad in [{b with handle := ⟨1,19⟩},{b with names := [[]]},{b with names := [[46]]},
      {b with names := [[46,46]]},{b with names := [[47]]},{b with names := [[0]]}] do
    if (run (world 12) (input 12) (.opened bad)).isSome then throw (IO.userError "identity")
  let w := world 12
  for alt in [{w with resolve := fun _ => some [47,46]}, {w with tree := fun _ => none},
      {w with edits := [⟨(1,[100]),some 9⟩]},
      {w with edits := [⟨(0,base),none⟩,⟨(0,base),some 1⟩]}] do
    if (run alt (input 12) (.opened b)).isSome then throw (IO.userError "tree")
  emit [↑first,↑second,8,10,↑wrong]

end DirectoryHost.Controls
