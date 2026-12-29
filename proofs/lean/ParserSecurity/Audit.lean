import ParserSecurity.Controls

open Lean

run_cmd do
  let expected := #[
    `ParserSecurity.Run.exact,
    `ParserSecurity.Run.pre,
    `ParserSecurity.Run.refused,
    `ParserSecurity.Walk.advance,
    `ParserSecurity.Walk.length,
    `ParserSecurity.Walk.path,
    `ParserSecurity.Walk.safe,
    `ParserSecurity.Walk.same,
    `ParserSecurity.abi,
    `ParserSecurity.available,
    `ParserSecurity.byte_range,
    `ParserSecurity.combined,
    `ParserSecurity.complete_observations,
    `ParserSecurity.confined,
    `ParserSecurity.continues,
    `ParserSecurity.counted,
    `ParserSecurity.distinct_control,
    `ParserSecurity.effect_of_step,
    `ParserSecurity.enforce,
    `ParserSecurity.equal_clock,
    `ParserSecurity.exists_walk,
    `ParserSecurity.extend_iff,
    `ParserSecurity.finishes,
    `ParserSecurity.forbidden_import,
    `ParserSecurity.forbidden_load,
    `ParserSecurity.forbidden_store,
    `ParserSecurity.frame,
    `ParserSecurity.frontier,
    `ParserSecurity.frontier_equal,
    `ParserSecurity.full_length,
    `ParserSecurity.funded,
    `ParserSecurity.guest,
    `ParserSecurity.import_allowed,
    `ParserSecurity.initial,
    `ParserSecurity.input_byte,
    `ParserSecurity.instruction,
    `ParserSecurity.invocation,
    `ParserSecurity.issuer_change,
    `ParserSecurity.loaded,
    `ParserSecurity.next_step,
    `ParserSecurity.no_retry,
    `ParserSecurity.observations,
    `ParserSecurity.outcome,
    `ParserSecurity.output,
    `ParserSecurity.page_equal,
    `ParserSecurity.page_update,
    `ParserSecurity.permitted,
    `ParserSecurity.preserve,
    `ParserSecurity.protected_denial,
    `ParserSecurity.protected_step,
    `ParserSecurity.range_equal,
    `ParserSecurity.reaches,
    `ParserSecurity.record_bytes,
    `ParserSecurity.refusal,
    `ParserSecurity.returns,
    `ParserSecurity.same_budget,
    `ParserSecurity.same_observation,
    `ParserSecurity.secure,
    `ParserSecurity.slice_append,
    `ParserSecurity.source,
    `ParserSecurity.step_sum,
    `ParserSecurity.stores,
    `ParserSecurity.success_agreement,
    `ParserSecurity.successive,
    `ParserSecurity.total,
    `ParserSecurity.untouched,
    `ParserSecurity.work_bound]
  let env ← getEnv
  let mut actual := #[]
  for (name, info) in env.constants.toList do
    if (`ParserSecurity).isPrefixOf name && !name.isInternal then
      match info with
      | .axiomInfo _ => throwError "Unexpected parser security axiom {name}"
      | .thmInfo _ =>
        if (← findDeclarationRanges? name).isSome && !(← isProjectionFn name) then
          actual := actual.push name
      | _ => pure ()
  unless actual.size == expected.size && expected.all actual.contains && actual.all expected.contains do
    throwError "Unexpected parser security theorem inventory {actual}"
  for name in expected do
    let some info := env.find? name | throwError "Missing theorem {name}"
    logInfo m!"Statement {name} : {info.type}"
    let axioms ← collectAxioms name
    for dep in axioms do
      unless #[`propext, `Quot.sound, `Classical.choice].contains dep do
        throwError "Unexpected assumption {dep} in {name}"
    IO.println s!"Audited {name} {axioms}"
