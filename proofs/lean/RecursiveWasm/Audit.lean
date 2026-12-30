import Lean
import RecursiveWasm.Controls

open Lean

-- Independent experiment. Never insert these results into a signed record.
run_cmd do
  let expected := #[
    `RecursiveWasm.Follows.cuts,
    `RecursiveWasm.Follows.early,
    `RecursiveWasm.Follows.head,
    `RecursiveWasm.Follows.idle,
    `RecursiveWasm.Follows.join,
    `RecursiveWasm.Follows.late,
    `RecursiveWasm.announced,
    `RecursiveWasm.append_steps,
    `RecursiveWasm.ascend,
    `RecursiveWasm.before_first,
    `RecursiveWasm.checked,
    `RecursiveWasm.complete_calls,
    `RecursiveWasm.completed,
    `RecursiveWasm.conservation,
    `RecursiveWasm.cost_cons,
    `RecursiveWasm.cut,
    `RecursiveWasm.cuts_on_first,
    `RecursiveWasm.debit_only,
    `RecursiveWasm.denied,
    `RecursiveWasm.depth_bound,
    `RecursiveWasm.descend,
    `RecursiveWasm.diagnostic,
    `RecursiveWasm.down_bound,
    `RecursiveWasm.drop_quiet,
    `RecursiveWasm.earliest,
    `RecursiveWasm.empty_run,
    `RecursiveWasm.exact_end,
    `RecursiveWasm.exact_time,
    `RecursiveWasm.execution,
    `RecursiveWasm.export_bytes,
    `RecursiveWasm.failed_calls,
    `RecursiveWasm.failure_depth,
    `RecursiveWasm.false_variants,
    `RecursiveWasm.first_byte,
    `RecursiveWasm.first_call,
    `RecursiveWasm.first_debit,
    `RecursiveWasm.flag_small,
    `RecursiveWasm.grammar,
    `RecursiveWasm.guard_run,
    `RecursiveWasm.guest_bytes,
    `RecursiveWasm.guest_valid,
    `RecursiveWasm.header_bytes,
    `RecursiveWasm.last_return,
    `RecursiveWasm.leaf_run,
    `RecursiveWasm.load_run,
    `RecursiveWasm.loses,
    `RecursiveWasm.lost_length,
    `RecursiveWasm.next_after,
    `RecursiveWasm.next_helper,
    `RecursiveWasm.no_credit,
    `RecursiveWasm.no_trap,
    `RecursiveWasm.open_depth,
    `RecursiveWasm.operand,
    `RecursiveWasm.output,
    `RecursiveWasm.ownership,
    `RecursiveWasm.paid_agreement,
    `RecursiveWasm.partial_calls,
    `RecursiveWasm.passes,
    `RecursiveWasm.payment_total,
    `RecursiveWasm.pays,
    `RecursiveWasm.peak,
    `RecursiveWasm.per_op,
    `RecursiveWasm.reads_lost,
    `RecursiveWasm.reads_won,
    `RecursiveWasm.recovered,
    `RecursiveWasm.refusal_site,
    `RecursiveWasm.returned,
    `RecursiveWasm.roundtrip,
    `RecursiveWasm.safe_prefix,
    `RecursiveWasm.same_depth,
    `RecursiveWasm.selection_iff,
    `RecursiveWasm.shapes,
    `RecursiveWasm.short,
    `RecursiveWasm.stack_ok,
    `RecursiveWasm.stack_types,
    `RecursiveWasm.stale,
    `RecursiveWasm.steps_bound,
    `RecursiveWasm.sub_one,
    `RecursiveWasm.success_depth,
    `RecursiveWasm.terminal,
    `RecursiveWasm.together,
    `RecursiveWasm.type_bytes,
    `RecursiveWasm.typed_agreement,
    `RecursiveWasm.unpaid_gap,
    `RecursiveWasm.validation,
    `RecursiveWasm.visibility,
    `RecursiveWasm.wins,
    `RecursiveWasm.won_length,
    `RecursiveWasm.word_eq]
  let env ← getEnv
  let mut actual := #[]
  for (name, info) in env.constants.toList do
    if (`RecursiveWasm).isPrefixOf name && !name.isInternal then
      match info with
      | .axiomInfo _ => throwError "Unexpected recursive Wasm axiom {name}"
      | .thmInfo _ =>
        if (← findDeclarationRanges? name).isSome && !(← isProjectionFn name) then
          actual := actual.push name
      | _ => pure ()
  unless actual.size == expected.size && expected.all actual.contains && actual.all expected.contains do
    throwError "Unexpected recursive Wasm theorem inventory {actual}"
  for name in expected do
    let some info := env.find? name | throwError "Missing theorem {name}"
    logInfo m!"Statement {name} : {info.type}"
    let axioms ← collectAxioms name
    for dep in axioms do
      unless #[`propext, `Quot.sound, `Classical.choice].contains dep do
        throwError "Unexpected assumption {dep} in {name}"
    IO.println s!"Audited {name} {axioms}"
