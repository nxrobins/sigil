import Lean
import TypedCore.Arithmetic

open Lean

-- Independent experiment. Never insert these results into a signed record.
run_cmd do
  let expected := #[`TypedCore.lookup, `TypedCore.write, `TypedCore.update_sound,
    `TypedCore.at_pc, `TypedCore.block_sound, `TypedCore.prefix_sound, `TypedCore.checked,
    `TypedCore.canonical, `TypedCore.start_eq, `TypedCore.sound, `TypedCore.echo_output,
    `TypedCore.usable]
  let env ← getEnv
  let mut actual := #[]
  for (name, info) in env.constants.toList do
    if (`TypedCore).isPrefixOf name && !name.isInternal then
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

namespace TypedCore
open Functional

private def ensure (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError msg)

private def flipped (bs : Bytes) (i : Nat) : Bytes :=
  bs.set i (bs[i]! ^^^ 1)

private def program (ops : List Op) : Program := ⟨List.replicate 5 .i64, [ops]⟩

private def accepts (term : Term) (prog : Program) : Bool :=
  let bytes := header ++ term.encode
  decide (check bytes bytes (Functional.encode prog).toByteArray = some (term, prog))

-- A balanced expression has a short parse depth even at the byte limit.
-- Each literal leaf adds 10 bytes, each parameter 15 and each sum 2.
private def bulk : Nat → Nat → Nat → Term
  | 0, _, count => if count = 0 then .lit 0 else .ptr
  | depth+1, leaves, count =>
    if leaves ≤ 1 then (if count = 0 then .lit 0 else .ptr)
    else
      let half := leaves / 2
      .add (bulk depth half (min half count)) (bulk depth (leaves-half) (count-half))

/-- Run only on literal sections extracted from the reviewed M1 echo record. -/
def controls (t d a : Bytes) : IO Unit := do
  let raw := a.toByteArray
  ensure (t.length == 77 && d.length == 77 && a.length == 232) "unexpected fixture"
  ensure (decide (check t d raw = some (echoTerm, Pilot.echo))) "incorrect echo"
  for i in [:t.length] do
    let bad := flipped t i
    ensure (check bad d raw).isNone s!"typed {i}"
    ensure (check t bad raw).isNone s!"desugared {i}"
    ensure (check bad bad raw).isNone s!"paired {i}"
  for i in [:a.length] do
    ensure (check t d (flipped a i).toByteArray).isNone s!"air {i}"
  for bad in [t.drop 1, t.dropLast, t ++ [0], t ++ t, List.replicate 65537 0] do
    ensure (check bad bad raw).isNone "typed framing"
  for bad in [a.dropLast, a ++ [0], a ++ a] do
    ensure (check t d bad.toByteArray).isNone "air framing"
  let full := header ++ (bulk 12 4000 3501).encode
  let over := header ++ (bulk 12 4003 3494).encode
  ensure (full.length == 65536 && (readBody full).isSome) "at typed byte limit"
  ensure (over.length == 65537 && (readBody over).isNone) "above typed byte limit"
  -- A shared intermediate is read twice and then overwritten.
  let sum := Term.add .ptr .len
  ensure (accepts (.mul sum sum) (program [.add 2 0 1, .mul 2 2 2, .ret 2])) "alias"
  ensure (accepts .ptr (program [.ret 0])) "no temporaries"
  let limit := program (List.replicate 12 (.lit 2 5) ++ [.ret 2])
  ensure (accepts (.lit 5) limit) "instruction limit"
  for word in ([0, 1, 4294967296, 9223372036854775808, 18446744073709551615] : List Word) do
    ensure (accepts (.add .len (.lit word)) (program [.lit 3 word, .add 3 1 3, .ret 3]))
      "word boundary"
  for op in [
      [.lit 2 4294967295, .mul 3 0 2, .add 2 3 1, .ret 2],
      [.lit 2 4294967296, .mul 3 0 2, .add 2 3 0, .ret 2],
      [.add 3 0 2, .ret 3], [.ret 4], [.load8 2 0, .ret 2],
      [.move 2 0, .ret 2], List.replicate 13 (.lit 2 5) ++ [.ret 2]] do
    let prog := program op
    let air := (Functional.encode prog).toByteArray
    ensure (decide (decode air = some prog)) "negative control is malformed"
    ensure (check t d air).isNone "wrong return or unsupported program"
  ensure (!accepts (.lit 5) (program (List.replicate 13 (.lit 2 5) ++ [.ret 2]))) "size"
  ensure (!accepts .ptr (program [.lit 0 1, .ret 0])) "parameter write"
  IO.println "Typed arithmetic replay passed. 463 single-position changes refused."

end TypedCore
