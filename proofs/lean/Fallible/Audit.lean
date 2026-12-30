import Lean
import Fallible.Controls

open Lean

-- Independent experiment. Never insert these results into a signed record.
run_cmd do
  let expected := #[
    `Fallible.actual_output,
    `Fallible.actual_pair,
    `Fallible.aligned,
    `Fallible.answer,
    `Fallible.bad_witness,
    `Fallible.bind_chain,
    `Fallible.both_reads,
    `Fallible.bounded_prefix,
    `Fallible.carrier_controls,
    `Fallible.changed_summary,
    `Fallible.charges,
    `Fallible.completed,
    `Fallible.copy_word,
    `Fallible.corrected_output,
    `Fallible.different,
    `Fallible.differs_on_return,
    `Fallible.digit_case,
    `Fallible.digit_leaf,
    `Fallible.disagrees,
    `Fallible.dispatch_rule,
    `Fallible.distinct_outcomes,
    `Fallible.distinct_targets,
    `Fallible.edited,
    `Fallible.emptyArm,
    `Fallible.endEmpty,
    `Fallible.endWrite,
    `Fallible.equivalent_layout,
    `Fallible.exact_reference,
    `Fallible.examples,
    `Fallible.execute,
    `Fallible.fail_closed,
    `Fallible.feasible_word,
    `Fallible.fields,
    `Fallible.first_error,
    `Fallible.fits_cons,
    `Fallible.fuel_join,
    `Fallible.funded,
    `Fallible.has_digits,
    `Fallible.heap_width,
    `Fallible.identity_leaf,
    `Fallible.instantiate,
    `Fallible.isolated,
    `Fallible.layout_iff,
    `Fallible.lexical,
    `Fallible.lexical_digit,
    `Fallible.lexical_pair,
    `Fallible.little_exact,
    `Fallible.little_width,
    `Fallible.match_rule,
    `Fallible.maxima,
    `Fallible.negative,
    `Fallible.next_result,
    `Fallible.no_cross_use,
    `Fallible.no_refinement,
    `Fallible.nonoverlap,
    `Fallible.one_page,
    `Fallible.ordered,
    `Fallible.orders,
    `Fallible.out_of_domain,
    `Fallible.pack_length,
    `Fallible.pack_result,
    `Fallible.paid_bytes,
    `Fallible.pair_result,
    `Fallible.positive,
    `Fallible.positive_control,
    `Fallible.prefix_of_run,
    `Fallible.preserved,
    `Fallible.refusal,
    `Fallible.resolution,
    `Fallible.restored,
    `Fallible.resume,
    `Fallible.retained,
    `Fallible.returned,
    `Fallible.same_dependencies,
    `Fallible.scaled_exact,
    `Fallible.selects,
    `Fallible.size_join,
    `Fallible.small,
    `Fallible.specialization_controls,
    `Fallible.specializes,
    `Fallible.start_pair,
    `Fallible.stored,
    `Fallible.supply,
    `Fallible.tight,
    `Fallible.try_rule,
    `Fallible.typed_contract,
    `Fallible.unchanged_error,
    `Fallible.unequal_packing,
    `Fallible.unique,
    `Fallible.verified_iff,
    `Fallible.visibility,
    `Fallible.writeArm]
  let env ← getEnv
  let mut actual := #[]
  for (name, info) in env.constants.toList do
    if (`Fallible).isPrefixOf name && !name.isInternal then
      match info with
      | .axiomInfo _ => throwError "Unexpected fallible call axiom {name}"
      | .thmInfo _ =>
        if (← findDeclarationRanges? name).isSome && !(← isProjectionFn name) then
          actual := actual.push name
      | _ => pure ()
  unless actual.size == expected.size && expected.all actual.contains && actual.all expected.contains do
    throwError "Unexpected fallible call theorem inventory {actual}"
  for name in expected do
    let some info := env.find? name | throwError "Missing theorem {name}"
    logInfo m!"Statement {name} : {info.type}"
    let axioms ← collectAxioms name
    for dep in axioms do
      unless #[`propext, `Quot.sound, `Classical.choice].contains dep do
        throwError "Unexpected assumption {dep} in {name}"
    IO.println s!"Audited {name} {axioms}"
