import WorkerRequest.Controls

open Lean

run_cmd do
  let expected := #[
    `WorkerRequest.approved_subject,
    `WorkerRequest.authorized,
    `WorkerRequest.before_invoke,
    `WorkerRequest.block_iff,
    `WorkerRequest.bounded_iff,
    `WorkerRequest.byte_iff,
    `WorkerRequest.call_reply,
    `WorkerRequest.checked_iff,
    `WorkerRequest.consume_iff,
    `WorkerRequest.decision_iff,
    `WorkerRequest.delivery,
    `WorkerRequest.emits,
    `WorkerRequest.exact_child,
    `WorkerRequest.exact_fields,
    `WorkerRequest.exact_packet,
    `WorkerRequest.failed_capture,
    `WorkerRequest.field_sizes,
    `WorkerRequest.fields_iff,
    `WorkerRequest.following,
    `WorkerRequest.for_pilot,
    `WorkerRequest.handle_iff,
    `WorkerRequest.history_fresh,
    `WorkerRequest.history_rejected,
    `WorkerRequest.history_success,
    `WorkerRequest.install_ready,
    `WorkerRequest.install_reply,
    `WorkerRequest.installs,
    `WorkerRequest.kind_iff,
    `WorkerRequest.lengths,
    `WorkerRequest.no_response,
    `WorkerRequest.nonce_iff,
    `WorkerRequest.operation_iff,
    `WorkerRequest.operations,
    `WorkerRequest.paired,
    `WorkerRequest.parent_snapshot,
    `WorkerRequest.parse_iff,
    `WorkerRequest.parsed,
    `WorkerRequest.per_endpoint,
    `WorkerRequest.policy_iff,
    `WorkerRequest.prepares,
    `WorkerRequest.projection,
    `WorkerRequest.ready_terms,
    `WorkerRequest.receives,
    `WorkerRequest.reconstruct,
    `WorkerRequest.record_size,
    `WorkerRequest.recovered,
    `WorkerRequest.replay_iff,
    `WorkerRequest.same_parent,
    `WorkerRequest.seals_size,
    `WorkerRequest.section_iff,
    `WorkerRequest.sent_exact,
    `WorkerRequest.serial,
    `WorkerRequest.snapshot_exact,
    `WorkerRequest.subject_iff,
    `WorkerRequest.suppressed,
    `WorkerRequest.unique,
    `WorkerRequest.wire_bound,
    `WorkerRequest.wrong_stable]
  let env ← getEnv
  let mut actual := #[]
  for (name, info) in env.constants.toList do
    if (`WorkerRequest).isPrefixOf name && !name.isInternal then
      match info with
      | .axiomInfo _ => throwError "Unexpected worker request axiom {name}"
      | .thmInfo _ =>
        if (← findDeclarationRanges? name).isSome && !(← isProjectionFn name) then
          actual := actual.push name
      | _ => pure ()
  unless actual.size == expected.size && expected.all actual.contains && actual.all expected.contains do
    throwError "Unexpected worker request theorem inventory {actual}"
  for name in expected do
    let some info := env.find? name | throwError "Missing theorem {name}"
    logInfo m!"Statement {name} : {info.type}"
    let axioms ← collectAxioms name
    for dep in axioms do
      unless #[`propext, `Quot.sound, `Classical.choice].contains dep do
        throwError "Unexpected assumption {dep} in {name}"
    IO.println s!"Audited {name} {axioms}"
