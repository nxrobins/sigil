import Lean
import ExpressionTyped.Controls

open Lean

-- Independent AIR refinement. Never insert these results into a signed record.
run_cmd do
  let expected := #[
    `ExpressionTyped.Before.refl,
    `ExpressionTyped.Before.trans,
    `ExpressionTyped.Checks.immutable,
    `ExpressionTyped.Checks.outdated,
    `ExpressionTyped.Checks.reused,
    `ExpressionTyped.Checks.stale_binding,
    `ExpressionTyped.Direct.agrees,
    `ExpressionTyped.Direct.alloc,
    `ExpressionTyped.Direct.assigns,
    `ExpressionTyped.Direct.before,
    `ExpressionTyped.Direct.binary,
    `ExpressionTyped.Direct.certified,
    `ExpressionTyped.Direct.checked_iff,
    `ExpressionTyped.Direct.checked_result,
    `ExpressionTyped.Direct.complete,
    `ExpressionTyped.Direct.control_iff,
    `ExpressionTyped.Direct.destination,
    `ExpressionTyped.Direct.direct,
    `ExpressionTyped.Direct.direct_air,
    `ExpressionTyped.Direct.expression_iff,
    `ExpressionTyped.Direct.finishRet,
    `ExpressionTyped.Direct.forgetFacts,
    `ExpressionTyped.Direct.halted,
    `ExpressionTyped.Direct.intermediate,
    `ExpressionTyped.Direct.live_result,
    `ExpressionTyped.Direct.load,
    `ExpressionTyped.Direct.localFacts,
    `ExpressionTyped.Direct.location,
    `ExpressionTyped.Direct.loopTest,
    `ExpressionTyped.Direct.needsLive,
    `ExpressionTyped.Direct.never_temp,
    `ExpressionTyped.Direct.place_ok,
    `ExpressionTyped.Direct.preserve,
    `ExpressionTyped.Direct.protect,
    `ExpressionTyped.Direct.read_action,
    `ExpressionTyped.Direct.read_assign,
    `ExpressionTyped.Direct.read_expr,
    `ExpressionTyped.Direct.read_root,
    `ExpressionTyped.Direct.read_sequence,
    `ExpressionTyped.Direct.remains,
    `ExpressionTyped.Direct.run_action,
    `ExpressionTyped.Direct.run_assign,
    `ExpressionTyped.Direct.run_expr,
    `ExpressionTyped.Direct.run_root,
    `ExpressionTyped.Direct.run_sequence,
    `ExpressionTyped.Direct.selected,
    `ExpressionTyped.Direct.sequence_iff,
    `ExpressionTyped.Direct.slot_injective,
    `ExpressionTyped.Direct.stable_name,
    `ExpressionTyped.Direct.stack,
    `ExpressionTyped.Direct.store,
    `ExpressionTyped.Direct.updated,
    `ExpressionTyped.Direct.valid_sequence,
    `ExpressionTyped.baseStep,
    `ExpressionTyped.binary_step,
    `ExpressionTyped.block_ops,
    `ExpressionTyped.bridge,
    `ExpressionTyped.compared,
    `ExpressionTyped.connected,
    `ExpressionTyped.count_exact,
    `ExpressionTyped.covers,
    `ExpressionTyped.cut_exposure,
    `ExpressionTyped.cut_order,
    `ExpressionTyped.delivers,
    `ExpressionTyped.dispatch_pair,
    `ExpressionTyped.display,
    `ExpressionTyped.done_cost,
    `ExpressionTyped.ended_iff,
    `ExpressionTyped.everyCut,
    `ExpressionTyped.everyStep,
    `ExpressionTyped.exit_log,
    `ExpressionTyped.extended,
    `ExpressionTyped.faster,
    `ExpressionTyped.fewer,
    `ExpressionTyped.final_log,
    `ExpressionTyped.funded_result,
    `ExpressionTyped.funded_time,
    `ExpressionTyped.gained,
    `ExpressionTyped.graph,
    `ExpressionTyped.graph0,
    `ExpressionTyped.graph1,
    `ExpressionTyped.holdStore,
    `ExpressionTyped.holdWrite,
    `ExpressionTyped.holds_empty,
    `ExpressionTyped.inert,
    `ExpressionTyped.inference,
    `ExpressionTyped.installed,
    `ExpressionTyped.instanceAt,
    `ExpressionTyped.joint,
    `ExpressionTyped.launch,
    `ExpressionTyped.learned,
    `ExpressionTyped.lexical,
    `ExpressionTyped.limit,
    `ExpressionTyped.lineCut,
    `ExpressionTyped.linked,
    `ExpressionTyped.merged,
    `ExpressionTyped.move,
    `ExpressionTyped.nextStep,
    `ExpressionTyped.op_exposure,
    `ExpressionTyped.operation,
    `ExpressionTyped.paired,
    `ExpressionTyped.pairs,
    `ExpressionTyped.positive,
    `ExpressionTyped.preserve,
    `ExpressionTyped.refused_iff,
    `ExpressionTyped.retained,
    `ExpressionTyped.safe,
    `ExpressionTyped.same,
    `ExpressionTyped.scope,
    `ExpressionTyped.settled_at,
    `ExpressionTyped.stabilized,
    `ExpressionTyped.statementFacts,
    `ExpressionTyped.steps_log,
    `ExpressionTyped.still,
    `ExpressionTyped.survives,
    `ExpressionTyped.terminal,
    `ExpressionTyped.unchanged,
    `ExpressionTyped.valid_truth,
    `ExpressionTyped.verified,
    `ExpressionTyped.visible,
    `ExpressionTyped.whenTrue]
  let env ← getEnv
  let mut actual := #[]
  for (name, info) in env.constants.toList do
    if (`ExpressionTyped).isPrefixOf name && !name.isInternal then
      match info with
      | .axiomInfo _ => throwError "Unexpected typed expression axiom {name}"
      | .thmInfo _ =>
        if (← findDeclarationRanges? name).isSome && !(← isProjectionFn name) then
          actual := actual.push name
      | _ => pure ()
  unless actual.size == expected.size && expected.all actual.contains && actual.all expected.contains do
    throwError "Unexpected typed expression theorem inventory {actual}"
  for name in expected do
    let some info := env.find? name | throwError "Missing theorem {name}"
    logInfo m!"Statement {name} : {info.type}"
    let axioms ← collectAxioms name
    for dep in axioms do
      unless #[`propext, `Quot.sound, `Classical.choice].contains dep do
        throwError "Unexpected assumption {dep} in {name}"
    IO.println s!"Audited {name} {axioms}"
