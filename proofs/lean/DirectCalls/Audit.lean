import Lean
import DirectCalls.Controls

open Lean

-- Independent experiment. Never insert these results into a signed record.
run_cmd do
  let expected := #[
    `DirectCalls.Example.checked,
    `DirectCalls.Example.indirect,
    `DirectCalls.Example.revision,
    `DirectCalls.Example.row,
    `DirectCalls.Example.run_all,
    `DirectCalls.Example.unrelated,
    `DirectCalls.Locality.any_reuse,
    `DirectCalls.Locality.exact_reuse,
    `DirectCalls.Locality.local_actions,
    `DirectCalls.Locality.local_body,
    `DirectCalls.Locality.local_route,
    `DirectCalls.Locality.rejected,
    `DirectCalls.Locality.same_check,
    `DirectCalls.Locality.same_inference,
    `DirectCalls.Locality.same_lookup,
    `DirectCalls.Locality.same_shape,
    `DirectCalls.Replacement.alternative,
    `DirectCalls.Replacement.at_cut,
    `DirectCalls.Replacement.bounds,
    `DirectCalls.Replacement.bracket,
    `DirectCalls.Replacement.coupled,
    `DirectCalls.Replacement.exchange,
    `DirectCalls.Replacement.helper,
    `DirectCalls.Replacement.increasing,
    `DirectCalls.Replacement.limits,
    `DirectCalls.Replacement.op_change,
    `DirectCalls.Replacement.ordinary,
    `DirectCalls.Replacement.original,
    `DirectCalls.Replacement.preserves,
    `DirectCalls.Replacement.same_view,
    `DirectCalls.Replacement.slot_order,
    `DirectCalls.Replacement.step_change,
    `DirectCalls.Replacement.substitution,
    `DirectCalls.Replacement.terminal,
    `DirectCalls.Replacement.timed,
    `DirectCalls.accumulate,
    `DirectCalls.activation,
    `DirectCalls.active,
    `DirectCalls.add_due,
    `DirectCalls.all_calls,
    `DirectCalls.all_nested,
    `DirectCalls.all_stale,
    `DirectCalls.at_debit,
    `DirectCalls.balanced,
    `DirectCalls.before_op,
    `DirectCalls.block_position,
    `DirectCalls.both_cuts,
    `DirectCalls.bounded,
    `DirectCalls.build_sound,
    `DirectCalls.call_bound,
    `DirectCalls.cell,
    `DirectCalls.checkedRow,
    `DirectCalls.checked_pair,
    `DirectCalls.closed,
    `DirectCalls.compatible,
    `DirectCalls.compose,
    `DirectCalls.correct_body,
    `DirectCalls.correct_pair,
    `DirectCalls.declared,
    `DirectCalls.depends,
    `DirectCalls.derivation,
    `DirectCalls.different_entry,
    `DirectCalls.distinct,
    `DirectCalls.earlier,
    `DirectCalls.entry_unique,
    `DirectCalls.exchange_clients,
    `DirectCalls.extend,
    `DirectCalls.frame,
    `DirectCalls.fresh_pair,
    `DirectCalls.funded,
    `DirectCalls.independent,
    `DirectCalls.infer_complete,
    `DirectCalls.invalid_binding,
    `DirectCalls.invalidated,
    `DirectCalls.issue_iff,
    `DirectCalls.law_iff,
    `DirectCalls.law_row,
    `DirectCalls.member,
    `DirectCalls.nested,
    `DirectCalls.no_launch,
    `DirectCalls.op_cut,
    `DirectCalls.order,
    `DirectCalls.outside,
    `DirectCalls.pad,
    `DirectCalls.pair_layout,
    `DirectCalls.parsed,
    `DirectCalls.play_append,
    `DirectCalls.play_resume,
    `DirectCalls.precise,
    `DirectCalls.precondition,
    `DirectCalls.protection,
    `DirectCalls.providers,
    `DirectCalls.rechecked,
    `DirectCalls.refresh_iff,
    `DirectCalls.refresh_image,
    `DirectCalls.reselect,
    `DirectCalls.responds,
    `DirectCalls.retains,
    `DirectCalls.reuse_iff,
    `DirectCalls.same_law,
    `DirectCalls.sites,
    `DirectCalls.stable_keys,
    `DirectCalls.stable_work,
    `DirectCalls.stale,
    `DirectCalls.stale_provider,
    `DirectCalls.start,
    `DirectCalls.study,
    `DirectCalls.supplies,
    `DirectCalls.tree,
    `DirectCalls.typed_target,
    `DirectCalls.underfunded,
    `DirectCalls.verify,
    `DirectCalls.visible_iff]
  let env ← getEnv
  let mut actual := #[]
  for (name, info) in env.constants.toList do
    if (`DirectCalls).isPrefixOf name && !name.isInternal then
      match info with
      | .axiomInfo _ => throwError "Unexpected direct call axiom {name}"
      | .thmInfo _ =>
        if (← findDeclarationRanges? name).isSome && !(← isProjectionFn name) then
          actual := actual.push name
      | _ => pure ()
  unless actual.size == expected.size && expected.all actual.contains && actual.all expected.contains do
    throwError "Unexpected direct call theorem inventory {actual}"
  for name in expected do
    let some info := env.find? name | throwError "Missing theorem {name}"
    logInfo m!"Statement {name} : {info.type}"
    let axioms ← collectAxioms name
    for dep in axioms do
      unless #[`propext, `Quot.sound, `Classical.choice].contains dep do
        throwError "Unexpected assumption {dep} in {name}"
    IO.println s!"Audited {name} {axioms}"
