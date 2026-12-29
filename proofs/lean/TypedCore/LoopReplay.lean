import Lean
import TypedCore.Profile
import Functional.Pilot.Check

open Lean

-- Independent experiment. Never insert these results into a signed record.
run_cmd do
  let expected := #[`TypedCore.Loop.read_exact, `TypedCore.Loop.compose, `TypedCore.Loop.stable,
    `TypedCore.Loop.operand_event, `TypedCore.Loop.operand_move, `TypedCore.Loop.statement_move,
    `TypedCore.Loop.history, `TypedCore.Loop.enter, `TypedCore.Loop.debit,
    `TypedCore.Loop.full_address, `TypedCore.Loop.read_byte, `TypedCore.Loop.increment_word,
    `TypedCore.Loop.test_byte, `TypedCore.Loop.advance, `TypedCore.Loop.hit,
    `TypedCore.Loop.eof, `TypedCore.Loop.unpaid, `TypedCore.Loop.reach_head,
    `TypedCore.Loop.enough, `TypedCore.Loop.finishes, `TypedCore.Loop.coverage,
    `TypedCore.Loop.pair, `TypedCore.Loop.along_steps, `TypedCore.Loop.extend,
    `TypedCore.Loop.same_end, `TypedCore.Loop.no_fault, `TypedCore.Loop.accounted,
    `TypedCore.Loop.ordered, `TypedCore.Loop.every, `TypedCore.Loop.sound,
    `TypedCore.Loop.expression_value, `TypedCore.Loop.target_check, `TypedCore.Loop.echo_return,
    `TypedCore.Loop.terminal, `TypedCore.Loop.endpoints, `TypedCore.Loop.typed_safe,
    `TypedCore.Loop.identity, `TypedCore.Loop.unique, `TypedCore.Loop.calls,
    `TypedCore.Loop.secured]
  let env ← getEnv
  let mut actual := #[]
  for (name, info) in env.constants.toList do
    if (`TypedCore.Loop).isPrefixOf name && !name.isInternal then
      match info with
      | .axiomInfo _ => throwError "Unexpected typed-core axiom {name}"
      | .thmInfo _ =>
        if (← findDeclarationRanges? name).isSome && !(← isProjectionFn name) then
          actual := actual.push name
      | _ => pure ()
  unless actual.size == expected.size && expected.all actual.contains do
    throwError "Unexpected typed-core theorem inventory {actual}"
  for name in expected do
    let some info := env.find? name | throwError "Missing theorem {name}"
    logInfo m!"Statement {name} : {info.type}"
    let axioms ← collectAxioms name
    for dep in axioms do
      unless #[`propext, `Quot.sound, `Classical.choice].contains dep do
        throwError "Unexpected assumption {dep} in {name}"
    IO.println s!"Audited {name} {axioms}"

namespace TypedCore.Loop
open Functional Pilot

private def ensure (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError msg)

private def flipped (bs : Wire) (i : Nat) : Wire :=
  bs.set i (bs[i]! ^^^ 1)

private def changes (s : Wasm.Subject) (m : Image) : IO Nat := do
  ensure (matchesImage s m) "capture rejected"
  for i in [:m.typed.length] do
    let bad := flipped m.typed i
    ensure (!matchesImage s {m with typed := bad}) s!"T {i}"
    ensure (!matchesImage s {m with desugared := bad}) s!"D {i}"
    ensure (!matchesImage s {m with typed := bad, desugared := bad}) s!"T+D {i}"
  let mut count := 3*m.typed.length
  let fields : List (ByteArray × (ByteArray → Image)) :=
    [(m.a0,fun b => {m with a0 := b}), (m.a1,fun b => {m with a1 := b}),
     (m.a2,fun b => {m with a2 := b}), (m.selection,fun b => {m with selection := b}),
     (m.inner,fun b => {m with inner := b}), (m.outer,fun b => {m with outer := b})]
  for (bs,replace) in fields do
    for i in [:bs.size] do
      let bad := bs.set! i (bs[i]! ^^^ 1)
      ensure (!matchesImage s (replace bad)) s!"lower stage {count}"
      count := count+1
    ensure (!matchesImage s (replace (bs.push 0))) "trailing data"
  return count

private def mismatched (s : Wasm.Subject) (m other : Image) : IO Unit := do
  for wrong in [other, {m with typed := other.typed, desugared := other.desugared},
      {other with typed := m.typed, desugared := m.desugared},
      {m with a0 := other.a0, a1 := other.a1, a2 := other.a2},
      {m with inner := other.inner}] do
    ensure (!matchesImage s wrong) "crossed evidence"

private def boundaries (l : Layout) (m : Image) : IO Unit := do
  for bad in [m.typed.dropLast, m.typed ++ [0], List.replicate 4097 0] do
    ensure ((read bad).isNone && !matchesImage (.line l) {m with typed := bad,desugared := bad}) "framing"
  for b in [Block.ret .byte, .ret .index, .bindIndex (.lit 0) (.ret .len)] do
    ensure (decide (read (wire b) = some b)) "syntax control"
    ensure (!matchesImage (.line l) {m with typed := wire b, desugared := wire b}) "unsupported program"
  for xs in [#[],#[0],#[10],#[13,10,255],Array.replicate 4096 255,
      (Array.replicate 4095 0).push 10] do
    for budget in [0, cost xs - 1, cost xs, cost xs + 1, 2^64 - 1] do
      let n := min budget (firstLF xs)
      ensure (decide (execute (tool l) xs budget (1+n*width l) = headAt l xs n (budget-n)))
        "loop state"
      let actual := execute (tool l) xs budget (bound xs)
      ensure (decide (actual = final xs budget actual.locals)) "terminal state"
      ensure (decide (tick xs actual = actual)) "unstable result"

def controls (copy line advance omitted stuck empty : Image) : IO Unit := do
  let mut count ← changes .echo copy
  for bad in [line,advance,omitted,stuck,empty] do
    mismatched .echo copy bad
  for (l,m,other) in [(Layout.normal,line,advance),(.early,advance,line)] do
    count := count + (← changes (.line l) m)
    boundaries l m
    for bad in [other,copy,omitted,stuck,empty] do
      mismatched (.line l) m bad
  IO.println s!"Typed profile passed. {count} single-position changes refused."

end TypedCore.Loop
