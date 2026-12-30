import ResultLowering.Correction

open Lean

run_cmd do
  let expected := #[
    `ResultLowering.agreement,
    `ResultLowering.complete,
    `ResultLowering.correct,
    `ResultLowering.edge,
    `ResultLowering.limit,
    `ResultLowering.observation,
    `ResultLowering.packed_address,
    `ResultLowering.payload_controls,
    `ResultLowering.recover,
    `ResultLowering.result,
    `ResultLowering.space,
    `ResultLowering.tariff]
  let env ← getEnv
  let mut actual := #[]
  for (name, info) in env.constants.toList do
    if (`ResultLowering).isPrefixOf name && !name.isInternal then
      match info with
      | .axiomInfo _ => throwError "Unexpected lowering axiom {name}"
      | .thmInfo _ =>
        if (← findDeclarationRanges? name).isSome && !(← isProjectionFn name) then
          actual := actual.push name
      | _ => pure ()
  unless actual.size == expected.size && expected.all actual.contains && actual.all expected.contains do
    throwError "Unexpected lowering theorem inventory {actual}"
  for name in expected do
    let some info := env.find? name | throwError "Missing theorem {name}"
    logInfo m!"Statement {name} : {info.type}"
    let axioms ← collectAxioms name
    for dep in axioms do
      unless #[`propext, `Quot.sound, `Classical.choice].contains dep do
        throwError "Unexpected assumption {dep} in {name}"
    IO.println s!"Audited {name} {axioms}"
