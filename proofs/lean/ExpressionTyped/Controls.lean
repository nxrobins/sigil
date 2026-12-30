import ExpressionTyped.Evidence
import Expressions.Controls

namespace ExpressionTyped
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase put finish Legal Protected Exit word base
  invalid assign Bin Sections)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Checks

theorem outdated :
    valid [(.id_tag,20,0)]
      [.set .id_tag none [] (.num 0)] (.ret (.get .id_tag [(20,0)])) = false := by
  decide +kernel

theorem stale_binding :
    declare [(.id_i,true,some 0)] (.set .id_i (some 8) [] (.num 0)) = none := by
  decide +kernel

theorem immutable :
    declare [(.id_tag,false,none)] (.set .id_tag none [] (.num 0)) = none := by
  decide +kernel

theorem reused :
    fits (install [(0,3)] 2 3) (.base (.copy 4 0)) (.base (.copy 5 3)) = none := by
  decide +kernel

def changes (g : Guest) (c : Capture) : IO Unit := do
  Tests.require (acceptsAll g c) "original"
  for (i,w) in c.typed.zipIdx.map Prod.swap do
    let edited := c.typed.set i (w+1)
    Tests.require (!acceptsAll g {c with typed := edited} &&
      !acceptsAll g {c with desugared := edited} &&
      !acceptsAll g {c with typed := edited,desugared := edited}) "typed change"
  let l := layout g
  let target := reference g
  Tests.require (validates (program g) target l) "original layout"
  for (pt,i) in l.zipIdx do
    Tests.require (!validates (program g) target (l.set i {pt with cursor := []})) "cursor"
    Tests.require (!validates (program g) target (l.set i {pt with bindings := []})) "links"
    let forged := {pt with facts := (.id_input_ptr,13,0)::pt.facts}
    Tests.require (!validates (program g) target (l.set i forged)) "unjustified fact"
  IO.println s!"Checked {3*c.typed.length} typed changes and {3*l.length} layout changes."

def testCase (g : Guest) (xs : Array UInt8) (due blocks : Nat) : IO Nat := do
  Tests.require (fee g xs == due && steps g xs == blocks) "cost or block count"
  let mut previous := 0
  for b in [:due+2] do
    let n := duration g xs b
    Tests.require ((if b ≤ due then previous < n else previous == n) && n ≤ blocks) "monotone"
    previous := n
    let prior := (execute g xs b (n-1)).state
    Tests.require (prior.phase == .live 0 && (readBack prior).isNone) "early"
    let final := (execute g xs b n).state
    let air := trace g xs b n
    Tests.require (final.phase == air.phase && final.world.log == air.world.log &&
      final.world.fuel == b-due && readBack final == readBack air) "endpoint"
    if b < due then
      Tests.require (final.phase == .refused && (readBack final).isNone) "short"
    else
      Tests.require (readBack final == some (spec g xs)) "funded"
  return due+2

def tests (p q : Capture) : IO Unit := do
  changes .interpreter p
  changes .compiler q
  let mut n := 0
  for r in casesToCheck do
    n := n + (← testCase .interpreter r.xs r.a r.n)
    n := n + (← testCase .compiler r.xs r.b r.k)
  IO.println s!"Checked {n} runs of the typed guests at and just before termination."

end Checks

end ExpressionTyped
