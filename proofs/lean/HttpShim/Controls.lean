import HttpShim.Probe

namespace HttpShim.Controls
open HttpHost Probe
open HttpHost.Controls (tag)
open HttpWatch.Probe (emit)

def fixed (k : Kind) (f : Nat) :=
  let i := (fixture k f).input
  let n := match k with
    | .get => 22
    | .post => 24
    | _ => i.memory.length
  call k i 0 (Int32.ofNat n)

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

def controls (b : Package) : IO Unit := do
  for k in [Kind.get,.post,.hdrs,.secret] do
    for f in List.range 36 do
      for m in List.range 3 do
        let some (row,outer,inner) := exercise b k f m (fixture k f)
          | throw (IO.userError s!"wrapper {tag k} {f} {m}")
        emit row
        emit (outer.map Int.ofNat)
        emit (inner.map Int.ofNat)
        if f = 0 ∨ f = 1 ∨ (9 ≤ f ∧ f ≤ 11) ∨ f ≥ 20 then
          let some (fixedRow,caller,callee) := exercise b k f m (fixed k f)
            | throw (IO.userError "guest")
          if row != fixedRow || outer != caller || inner != callee then
            throw (IO.userError "guest projection")
  let first ← edits b true
  let second ← edits b false
  if linked {b with parent := {b.parent with reader := []}} then throw (IO.userError "parent")
  for i in List.range 3 do
    if linked {b with limits := b.limits.set i 0} then throw (IO.userError "limit")
  emit [↑first,↑second,4]

end HttpShim.Controls
