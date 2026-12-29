import Lean
import ExpressionWasm.Controls

open Lean

-- Restricted expression guests. Never insert these results into a signed record.
run_cmd do
  let expected := #[
    `ExpressionWasm.Controls.count_exact,
    `ExpressionWasm.Span.join,
    `ExpressionWasm.accounted,
    `ExpressionWasm.action_progress,
    `ExpressionWasm.add_time,
    `ExpressionWasm.admin_step,
    `ExpressionWasm.advance_walk,
    `ExpressionWasm.basic_segment,
    `ExpressionWasm.before_last,
    `ExpressionWasm.between,
    `ExpressionWasm.branch_progress,
    `ExpressionWasm.budget_table,
    `ExpressionWasm.charging,
    `ExpressionWasm.check_iff,
    `ExpressionWasm.checked_code,
    `ExpressionWasm.code_cons,
    `ExpressionWasm.coherent,
    `ExpressionWasm.complete,
    `ExpressionWasm.compose,
    `ExpressionWasm.conditional,
    `ExpressionWasm.correspondence,
    `ExpressionWasm.decrease,
    `ExpressionWasm.distinct,
    `ExpressionWasm.earlier,
    `ExpressionWasm.effect_ok,
    `ExpressionWasm.elapsed_order,
    `ExpressionWasm.ended,
    `ExpressionWasm.entry,
    `ExpressionWasm.exact_bound,
    `ExpressionWasm.exact_launch,
    `ExpressionWasm.execution,
    `ExpressionWasm.exhausted,
    `ExpressionWasm.exists_link,
    `ExpressionWasm.exit_bound,
    `ExpressionWasm.exit_sound,
    `ExpressionWasm.extract_ok,
    `ExpressionWasm.finite,
    `ExpressionWasm.forward,
    `ExpressionWasm.halt_iff,
    `ExpressionWasm.halted,
    `ExpressionWasm.image_store,
    `ExpressionWasm.import_args,
    `ExpressionWasm.invalidate,
    `ExpressionWasm.joint,
    `ExpressionWasm.launch_iff,
    `ExpressionWasm.link_at,
    `ExpressionWasm.loop_test,
    `ExpressionWasm.module_bytes,
    `ExpressionWasm.monotone,
    `ExpressionWasm.next_state,
    `ExpressionWasm.no_early,
    `ExpressionWasm.no_early_block,
    `ExpressionWasm.no_early_exit,
    `ExpressionWasm.no_early_op,
    `ExpressionWasm.no_trap,
    `ExpressionWasm.numeric_segment,
    `ExpressionWasm.one_atom,
    `ExpressionWasm.one_block,
    `ExpressionWasm.op_small,
    `ExpressionWasm.ordered,
    `ExpressionWasm.outcome,
    `ExpressionWasm.parse_exact,
    `ExpressionWasm.partial_span,
    `ExpressionWasm.prefixes,
    `ExpressionWasm.prepared,
    `ExpressionWasm.preserved,
    `ExpressionWasm.progress,
    `ExpressionWasm.protected_run,
    `ExpressionWasm.reached,
    `ExpressionWasm.rebate_paid,
    `ExpressionWasm.resume_store,
    `ExpressionWasm.reverse_block,
    `ExpressionWasm.reverse_cut,
    `ExpressionWasm.reverse_typed,
    `ExpressionWasm.round_trip,
    `ExpressionWasm.running_iff,
    `ExpressionWasm.running_image,
    `ExpressionWasm.scalar_step,
    `ExpressionWasm.seen,
    `ExpressionWasm.segment_sound,
    `ExpressionWasm.segments,
    `ExpressionWasm.selected,
    `ExpressionWasm.settled_sync,
    `ExpressionWasm.simulate,
    `ExpressionWasm.single,
    `ExpressionWasm.slice_exact,
    `ExpressionWasm.sound,
    `ExpressionWasm.stable_final,
    `ExpressionWasm.stamp_at_zero,
    `ExpressionWasm.stamp_final,
    `ExpressionWasm.stamp_order,
    `ExpressionWasm.stamp_typed,
    `ExpressionWasm.stamped,
    `ExpressionWasm.straight,
    `ExpressionWasm.stream_bytes,
    `ExpressionWasm.sync_end,
    `ExpressionWasm.terminates_as,
    `ExpressionWasm.time_order,
    `ExpressionWasm.total_time,
    `ExpressionWasm.transfer_bound,
    `ExpressionWasm.typed_tools,
    `ExpressionWasm.unconditional,
    `ExpressionWasm.uniform,
    `ExpressionWasm.validation,
    `ExpressionWasm.verified,
    `ExpressionWasm.within_block,
    `ExpressionWasm.zero_cut,
    `ExpressionWasm.zero_sync]
  let env ← getEnv
  let mut actual := #[]
  for (name, info) in env.constants.toList do
    if (`ExpressionWasm).isPrefixOf name && !name.isInternal then
      match info with
      | .axiomInfo _ => throwError "Unexpected expression Wasm axiom {name}"
      | .thmInfo _ =>
        if (← findDeclarationRanges? name).isSome && !(← isProjectionFn name) then
          actual := actual.push name
      | _ => pure ()
  unless actual.size == expected.size && expected.all actual.contains && actual.all expected.contains do
    throwError "Unexpected expression Wasm theorem inventory {actual}"
  for name in expected do
    let some info := env.find? name | throwError "Missing theorem {name}"
    logInfo m!"Statement {name} : {info.type}"
    let axioms ← collectAxioms name
    for dep in axioms do
      unless #[`propext, `Quot.sound, `Classical.choice].contains dep do
        throwError "Unexpected assumption {dep} in {name}"
    IO.println s!"Audited {name} {axioms}"
