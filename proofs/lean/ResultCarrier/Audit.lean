import ResultCarrier.Evidence

open Lean

run_cmd do
  let expected := #[
    `ResultCarrier.aligned_segment,
    `ResultCarrier.boundary,
    `ResultCarrier.construct,
    `ResultCarrier.contract,
    `ResultCarrier.debit,
    `ResultCarrier.exact_subject,
    `ResultCarrier.layout,
    `ResultCarrier.pair_eq,
    `ResultCarrier.qualified_iff,
    `ResultCarrier.refused_payload,
    `ResultCarrier.registration,
    `ResultCarrier.reject_eager,
    `ResultCarrier.round_trip,
    `ResultCarrier.same_trace,
    `ResultCarrier.scan_eq,
    `ResultCarrier.sites,
    `ResultCarrier.space,
    `ResultCarrier.stale,
    `ResultCarrier.syntax_injective,
    `ResultCarrier.translated,
    `ResultCarrier.translation]
  let env ← getEnv
  let mut actual := #[]
  for (name, info) in env.constants.toList do
    if (`ResultCarrier).isPrefixOf name && !name.isInternal then
      match info with
      | .axiomInfo _ => throwError "Unexpected carrier axiom {name}"
      | .thmInfo _ =>
        if (← findDeclarationRanges? name).isSome && !(← isProjectionFn name) then
          actual := actual.push name
      | _ => pure ()
  unless actual.size == expected.size && expected.all actual.contains && actual.all expected.contains do
    throwError "Unexpected carrier theorem inventory {actual}"
  for name in expected do
    let some info := env.find? name | throwError "Missing theorem {name}"
    logInfo m!"Statement {name} : {info.type}"
    let axioms ← collectAxioms name
    for dep in axioms do
      unless #[`propext, `Quot.sound, `Classical.choice].contains dep do
        throwError "Unexpected assumption {dep} in {name}"
    IO.println s!"Audited {name} {axioms}"
