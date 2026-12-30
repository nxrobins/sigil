import ResultOrigin.Controls

open Lean

run_cmd do
  let expected := #[
    `ResultOrigin.changed_owner,
    `ResultOrigin.collisions,
    `ResultOrigin.contract,
    `ResultOrigin.distinct_refused,
    `ResultOrigin.exact_subject,
    `ResultOrigin.no_caller,
    `ResultOrigin.no_swap,
    `ResultOrigin.one_marker,
    `ResultOrigin.only_append,
    `ResultOrigin.registration_iff,
    `ResultOrigin.reuse_iff,
    `ResultOrigin.unbound,
    `ResultOrigin.wrong_issuer]
  let env ← getEnv
  let mut actual := #[]
  for (name, info) in env.constants.toList do
    if (`ResultOrigin).isPrefixOf name && !name.isInternal then
      match info with
      | .axiomInfo _ => throwError "Unexpected origin axiom {name}"
      | .thmInfo _ =>
        if (← findDeclarationRanges? name).isSome && !(← isProjectionFn name) then
          actual := actual.push name
      | _ => pure ()
  unless actual.size == expected.size && expected.all actual.contains && actual.all expected.contains do
    throwError "Unexpected origin theorem inventory {actual}"
  for name in expected do
    let some info := env.find? name | throwError "Missing theorem {name}"
    logInfo m!"Statement {name} : {info.type}"
    let axioms ← collectAxioms name
    for dep in axioms do
      unless #[`propext, `Quot.sound, `Classical.choice].contains dep do
        throwError "Unexpected assumption {dep} in {name}"
    IO.println s!"Audited {name} {axioms}"
