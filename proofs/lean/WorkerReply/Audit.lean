import WorkerReply.Controls

open Lean

run_cmd do
  let expected := #[
    `WorkerReply.accepted,
    `WorkerReply.compare_iff,
    `WorkerReply.compared,
    `WorkerReply.complete_iff,
    `WorkerReply.deadline_priority,
    `WorkerReply.deadline_refusal,
    `WorkerReply.decision_eq,
    `WorkerReply.decode_iff,
    `WorkerReply.delivery_priority,
    `WorkerReply.digest_exact,
    `WorkerReply.distinct,
    `WorkerReply.drain_iff,
    `WorkerReply.erase_fresh,
    `WorkerReply.exact_word,
    `WorkerReply.expected_valid,
    `WorkerReply.field_split,
    `WorkerReply.frame_size,
    `WorkerReply.hash_target,
    `WorkerReply.honest,
    `WorkerReply.install_iff,
    `WorkerReply.linked,
    `WorkerReply.lost,
    `WorkerReply.observed,
    `WorkerReply.overflow_priority,
    `WorkerReply.payload_iff,
    `WorkerReply.prefix_size,
    `WorkerReply.ready_size,
    `WorkerReply.refused,
    `WorkerReply.reply_layout,
    `WorkerReply.reply_length,
    `WorkerReply.request_layout,
    `WorkerReply.request_unique,
    `WorkerReply.secured,
    `WorkerReply.strip_iff,
    `WorkerReply.transport_iff,
    `WorkerReply.visible_eq,
    `WorkerReply.word_iff,
    `WorkerReply.word_split]
  let env ← getEnv
  let mut actual := #[]
  for (name, info) in env.constants.toList do
    if (`WorkerReply).isPrefixOf name && !name.isInternal then
      match info with
      | .axiomInfo _ => throwError "Unexpected worker reply axiom {name}"
      | .thmInfo _ =>
        if (← findDeclarationRanges? name).isSome && !(← isProjectionFn name) then
          actual := actual.push name
      | _ => pure ()
  unless actual.size == expected.size && expected.all actual.contains && actual.all expected.contains do
    throwError "Unexpected worker reply theorem inventory {actual}"
  for name in expected do
    let some info := env.find? name | throwError "Missing theorem {name}"
    logInfo m!"Statement {name} : {info.type}"
    let axioms ← collectAxioms name
    for dep in axioms do
      unless #[`propext, `Quot.sound, `Classical.choice].contains dep do
        throwError "Unexpected assumption {dep} in {name}"
    IO.println s!"Audited {name} {axioms}"
