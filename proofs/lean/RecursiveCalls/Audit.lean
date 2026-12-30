import Lean
import RecursiveCalls.Controls

open Lean

-- Independent experiment. Never insert these results into a signed record.
run_cmd do
  let expected := #[
    `RecursiveCalls.accepted,
    `RecursiveCalls.air_main,
    `RecursiveCalls.all_stages,
    `RecursiveCalls.alternate,
    `RecursiveCalls.audit,
    `RecursiveCalls.bad_debits,
    `RecursiveCalls.bad_groups,
    `RecursiveCalls.bad_images,
    `RecursiveCalls.blocks_complete,
    `RecursiveCalls.blocks_sound,
    `RecursiveCalls.call_entry,
    `RecursiveCalls.certified,
    `RecursiveCalls.chain_size,
    `RecursiveCalls.dependency_edits,
    `RecursiveCalls.descent,
    `RecursiveCalls.entry,
    `RecursiveCalls.exact_run,
    `RecursiveCalls.exhausted,
    `RecursiveCalls.expanded,
    `RecursiveCalls.found,
    `RecursiveCalls.funded_iff,
    `RecursiveCalls.helpers,
    `RecursiveCalls.invalid,
    `RecursiveCalls.invoice,
    `RecursiveCalls.lowering,
    `RecursiveCalls.match_iff,
    `RecursiveCalls.node,
    `RecursiveCalls.ops_complete,
    `RecursiveCalls.ops_sound,
    `RecursiveCalls.paid_correct,
    `RecursiveCalls.paid_main,
    `RecursiveCalls.parity_base,
    `RecursiveCalls.parity_checks,
    `RecursiveCalls.parity_derivation,
    `RecursiveCalls.parity_id,
    `RecursiveCalls.parity_lookup,
    `RecursiveCalls.parity_rank,
    `RecursiveCalls.parity_row,
    `RecursiveCalls.parity_step,
    `RecursiveCalls.payment,
    `RecursiveCalls.persists,
    `RecursiveCalls.progress,
    `RecursiveCalls.public_result,
    `RecursiveCalls.reach,
    `RecursiveCalls.realizes,
    `RecursiveCalls.refresh,
    `RecursiveCalls.refused,
    `RecursiveCalls.replace_group,
    `RecursiveCalls.resources,
    `RecursiveCalls.safe,
    `RecursiveCalls.same_walk,
    `RecursiveCalls.self_recursion,
    `RecursiveCalls.short_chain,
    `RecursiveCalls.siblings,
    `RecursiveCalls.sound,
    `RecursiveCalls.stacked,
    `RecursiveCalls.stage,
    `RecursiveCalls.tight,
    `RecursiveCalls.transfer,
    `RecursiveCalls.typed_main,
    `RecursiveCalls.typed_simulates,
    `RecursiveCalls.unpack,
    `RecursiveCalls.verified,
    `RecursiveCalls.well_nested,
    `RecursiveCalls.word]
  let env ← getEnv
  let mut actual := #[]
  for (name, info) in env.constants.toList do
    if (`RecursiveCalls).isPrefixOf name && !name.isInternal then
      match info with
      | .axiomInfo _ => throwError "Unexpected recursive call axiom {name}"
      | .thmInfo _ =>
        if (← findDeclarationRanges? name).isSome && !(← isProjectionFn name) then
          actual := actual.push name
      | _ => pure ()
  unless actual.size == expected.size && expected.all actual.contains && actual.all expected.contains do
    throwError "Unexpected recursive call theorem inventory {actual}"
  for name in expected do
    let some info := env.find? name | throwError "Missing theorem {name}"
    logInfo m!"Statement {name} : {info.type}"
    let axioms ← collectAxioms name
    for dep in axioms do
      unless #[`propext, `Quot.sound, `Classical.choice].contains dep do
        throwError "Unexpected assumption {dep} in {name}"
    IO.println s!"Audited {name} {axioms}"
