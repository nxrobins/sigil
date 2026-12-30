import WorkerStream.Controls

open Lean

run_cmd do
  let expected := #[
    `WorkerStream.acknowledgement,
    `WorkerStream.actual,
    `WorkerStream.alignment,
    `WorkerStream.appended,
    `WorkerStream.attainable,
    `WorkerStream.attainable_call,
    `WorkerStream.attainable_install,
    `WorkerStream.channel_iff,
    `WorkerStream.clamp_le,
    `WorkerStream.clean_iff,
    `WorkerStream.clocks,
    `WorkerStream.connected,
    `WorkerStream.coupled,
    `WorkerStream.criteria,
    `WorkerStream.decided,
    `WorkerStream.erasure,
    `WorkerStream.exchange_iff,
    `WorkerStream.execution,
    `WorkerStream.external,
    `WorkerStream.faithful,
    `WorkerStream.for_pilot,
    `WorkerStream.fragments,
    `WorkerStream.healthy,
    `WorkerStream.history_eq,
    `WorkerStream.identifies,
    `WorkerStream.immediate_clean,
    `WorkerStream.invariant,
    `WorkerStream.launch_iff,
    `WorkerStream.linux_address,
    `WorkerStream.ordering,
    `WorkerStream.platform_checks,
    `WorkerStream.prefix_safe,
    `WorkerStream.preserves,
    `WorkerStream.progress,
    `WorkerStream.real_bytes,
    `WorkerStream.received_iff,
    `WorkerStream.restricted_iff,
    `WorkerStream.resumed,
    `WorkerStream.scan_iff,
    `WorkerStream.secure,
    `WorkerStream.segmentation,
    `WorkerStream.signed_fields,
    `WorkerStream.start_sound,
    `WorkerStream.step_sound,
    `WorkerStream.transfer,
    `WorkerStream.unchecked,
    `WorkerStream.withheld,
    `WorkerStream.wrong_result]
  let env ← getEnv
  let mut actual := #[]
  for (name, info) in env.constants.toList do
    if (`WorkerStream).isPrefixOf name && !name.isInternal then
      match info with
      | .axiomInfo _ => throwError "Unexpected worker stream axiom {name}"
      | .thmInfo _ =>
        if (← findDeclarationRanges? name).isSome && !(← isProjectionFn name) then
          actual := actual.push name
      | _ => pure ()
  unless actual.size == expected.size && expected.all actual.contains && actual.all expected.contains do
    throwError "Unexpected worker stream theorem inventory {actual}"
  for name in expected do
    let some info := env.find? name | throwError "Missing theorem {name}"
    logInfo m!"Statement {name} : {info.type}"
    let axioms ← collectAxioms name
    for dep in axioms do
      unless #[`propext, `Quot.sound, `Classical.choice].contains dep do
        throwError "Unexpected assumption {dep} in {name}"
    IO.println s!"Audited {name} {axioms}"
