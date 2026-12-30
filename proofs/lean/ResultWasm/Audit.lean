import ResultWasm.Controls

open Lean

run_cmd do
  let expected := #[
    `ResultWasm.Metered.blocked,
    `ResultWasm.Metered.cut,
    `ResultWasm.Metered.path,
    `ResultWasm.Metered.unique,
    `ResultWasm.Path.join,
    `ResultWasm.Path.position,
    `ResultWasm.Path.updates,
    `ResultWasm.Step.numeric_stack,
    `ResultWasm.Step.position,
    `ResultWasm.Step.updates,
    `ResultWasm.accounting,
    `ResultWasm.address,
    `ResultWasm.affordable_prefix,
    `ResultWasm.alignment,
    `ResultWasm.allocate_position,
    `ResultWasm.arg_bytes,
    `ResultWasm.atom_position,
    `ResultWasm.boundaries,
    `ResultWasm.certified,
    `ResultWasm.changed,
    `ResultWasm.combine_pair,
    `ResultWasm.completion,
    `ResultWasm.contract,
    `ResultWasm.conversions,
    `ResultWasm.denied,
    `ResultWasm.deterministic,
    `ResultWasm.digit,
    `ResultWasm.dispatch,
    `ResultWasm.dispatch_route,
    `ResultWasm.eligible_iff,
    `ResultWasm.enterPair,
    `ResultWasm.eq32,
    `ResultWasm.every_run,
    `ResultWasm.exact64,
    `ResultWasm.exact_image,
    `ResultWasm.exclusive,
    `ResultWasm.execution,
    `ResultWasm.expansion,
    `ResultWasm.exports_bytes,
    `ResultWasm.first_tag,
    `ResultWasm.forget_quiet,
    `ResultWasm.grammar,
    `ResultWasm.ignore_output,
    `ResultWasm.imports_only,
    `ResultWasm.init,
    `ResultWasm.initialized_bytes,
    `ResultWasm.invalid_bytes,
    `ResultWasm.invoke_updates,
    `ResultWasm.last_tag,
    `ResultWasm.linkage,
    `ResultWasm.memory,
    `ResultWasm.metering,
    `ResultWasm.minus64,
    `ResultWasm.mutations,
    `ResultWasm.op_updates,
    `ResultWasm.original,
    `ResultWasm.output_length,
    `ResultWasm.pack_return,
    `ResultWasm.packed_result,
    `ResultWasm.pair,
    `ResultWasm.pass,
    `ResultWasm.payment,
    `ResultWasm.plus64,
    `ResultWasm.prefix_memory,
    `ResultWasm.prefix_path,
    `ResultWasm.prelude_bytes,
    `ResultWasm.proposal_updates,
    `ResultWasm.publishes,
    `ResultWasm.read_result,
    `ResultWasm.request,
    `ResultWasm.roundtrip,
    `ResultWasm.sealed_record,
    `ResultWasm.send_output,
    `ResultWasm.short_return,
    `ResultWasm.short_start,
    `ResultWasm.signature_bytes,
    `ResultWasm.signed_order,
    `ResultWasm.simulation,
    `ResultWasm.sound,
    `ResultWasm.stop,
    `ResultWasm.stopped,
    `ResultWasm.store8,
    `ResultWasm.stream_bytes,
    `ResultWasm.times64,
    `ResultWasm.unchanged,
    `ResultWasm.validation,
    `ResultWasm.visible_ticks]
  let env ← getEnv
  let mut actual := #[]
  for (name, info) in env.constants.toList do
    if (`ResultWasm).isPrefixOf name && !name.isInternal then
      match info with
      | .axiomInfo _ => throwError "Unexpected guest axiom {name}"
      | .thmInfo _ =>
        if (← findDeclarationRanges? name).isSome && !(← isProjectionFn name) then
          actual := actual.push name
      | _ => pure ()
  unless actual.size == expected.size && expected.all actual.contains && actual.all expected.contains do
    throwError "Unexpected guest theorem inventory {actual}"
  for name in expected do
    let some info := env.find? name | throwError "Missing theorem {name}"
    logInfo m!"Statement {name} : {info.type}"
    let axioms ← collectAxioms name
    for dep in axioms do
      unless #[`propext, `Quot.sound, `Classical.choice].contains dep do
        throwError "Unexpected assumption {dep} in {name}"
    IO.println s!"Audited {name} {axioms}"
