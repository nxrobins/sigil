import CompilationIdentity.Join

open Lean

run_cmd do
  let expected := #[
    `CompilationIdentity.Entry.activity,
    `CompilationIdentity.Entry.realized,
    `CompilationIdentity.actual_root,
    `CompilationIdentity.checked,
    `CompilationIdentity.distinct,
    `CompilationIdentity.exact,
    `CompilationIdentity.graph_unique,
    `CompilationIdentity.join,
    `CompilationIdentity.ordinary_refused,
    `CompilationIdentity.raw,
    `CompilationIdentity.raw_unique,
    `CompilationIdentity.selected,
    `CompilationIdentity.stale,
    `CompilationIdentity.unambiguous]
  let env ← getEnv
  let mut actual := #[]
  for (name, info) in env.constants.toList do
    if (`CompilationIdentity).isPrefixOf name && !name.isInternal then
      match info with
      | .axiomInfo _ => throwError "Unexpected identity axiom {name}"
      | .thmInfo _ =>
        if (← findDeclarationRanges? name).isSome && !(← isProjectionFn name) then
          actual := actual.push name
      | _ => pure ()
  unless actual.size == expected.size && expected.all actual.contains && actual.all expected.contains do
    throwError "Unexpected identity theorem inventory {actual}"
  for name in expected do
    let some info := env.find? name | throwError "Missing theorem {name}"
    logInfo m!"Statement {name} : {info.type}"
    let axioms ← collectAxioms name
    for dep in axioms do
      unless #[`propext, `Quot.sound, `Classical.choice].contains dep do
        throwError "Unexpected assumption {dep} in {name}"
    IO.println s!"Audited {name} {axioms}"
