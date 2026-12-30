import CodecTyped.Evidence
import Codec.Controls

namespace Codec.Typed
open Air

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Tests
open Air.Controls

theorem stale :
    let x := Key.id_input_ptr
    let overwrite := Action.set x none [(13,1024)] (.num 17)
    let fs := [(x,13,1024)]
    valid fs [overwrite] (.ret (.get x [])) = true ∧
    valid [] [overwrite] (.ret (.get x [])) = false ∧
    valid fs [overwrite] (.ret (.get x [(13,1024)])) = false := by
  decide +kernel

def perturb (t : Tool) (c : Observed) : IO Nat := do
  expect (accepts t c) "unrecognized capture"
  for (x,j) in c.typed.zipIdx do
    let edit := c.typed.set j (x ^^^ 1)
    expect (!accepts t {c with typed := edit}) "changed input"
    expect (!accepts t {c with lowered := edit}) "changed desugaring"
    expect (!accepts t {c with typed := edit, lowered := edit}) "changed pair"
  let fn := (entry t).meter
  let check := validates (program t) fn
  let l := layout t
  expect (check l && l.length == fn.blocks.length) "incomplete graph"
  expect (!check (l.dropLast)) "missing block"
  expect (!check (l ++ l)) "extra block"
  expect (!check (l.map fun p => {p with bindings := []})) "missing links"
  -- DBC-0a dropped every annotation on the mutable divisor. The streaming
  -- encoder alone now validates without layout facts. Pin both directions
  -- and require the linker to reject invented facts at every program point.
  let stripped := l.map fun p => {p with facts := []}
  expect (check stripped == decide (t = .streamEncode)) "layout fact dependency"
  expect (!validates (program t) (entry t) l) "missing debits"
  for j in [:l.length] do
    let some pt := l[j]? | throw (IO.userError "bad index")
    expect (!check (l.set j {pt with cursor := []})) "lost continuation"
    let forged := {pt with facts := (.id_input_ptr,13,0)::pt.facts}
    expect (!check (l.set j forged)) "unjustified fact"
  return 3*c.typed.length

def compare (t : Tool) (xs : Array Byte) : IO Nat := do
  let plan := schedule t xs
  for b in [:plan.fee+2] do
    let u := execute t xs b plan.ticks
    let s := fast (real t) false (entry t).meter plan.ticks (begin xs b)
    expect (u.state.world == s.world && u.state.phase == s.phase) "different final state"
    let y := if plan.fee ≤ b then some (t.compute xs.toList) else none
    expect (readResult u.state == y) "typed visibility"
    let mut p := start (program t) xs b
    let mut q := begin xs b
    for _ in [:plan.ticks] do
      let ops := (pending p.cursor).events
      for i in [:ops.length+1] do
        let v := within t p i
        let w := cut (real t) (entry t).meter q i
        let ph := match w.phase with | .live _ => Phase.live 0 | f => f
        expect (v.phase == ph && v.world == w.world && readResult v == readResult w)
          "different partial state"
      p := tick t p
      q := step (real t) false (entry t).meter q
  return plan.fee+2

def tests (a b c d : Observed) : IO Unit := do
  let mut edits := 0
  let mut runs := 0
  let mut accepted := 0
  let all := [a,b,c,d]
  for (t,s) in tools.zip all do
    edits := edits + (← perturb t s)
    for u in all do
      for v in all do
        for w in all do
          let yes := accepts t ⟨u.typed,v.lowered,w.code⟩
          expect (yes == decide (s = u ∧ s = v ∧ s = w)) "crossed subjects"
          if yes then accepted := accepted+1
    let inputs := if t.encoder then ["","f","fo","foo","foob","abcde","abcdef"]
      else ["","Zg==","Zm8=","Zm9v","Zm9vYg==","a","AA=A","AA==AA==","AB==","AAB=",
        "!!!!","A!!!","AA!!","AAA!","Zm9v!!!!"]
    for x in (inputs.map bytes ++ [[255,0,128,254]]) do
      runs := runs + (← compare t x.toArray)
  IO.println s!"Accepted {accepted} of 256 T/D/AIR groupings. Refused {edits} word edits."
  let points := (tools.map fun t => (layout t).length).sum
  IO.println s!"Checked {points} lost continuations, {points} forged facts, 20 layout controls and {runs} budget cases."

end Tests
end Codec.Typed
