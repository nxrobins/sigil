import Lean
import CodecTyped.Controls

open Lean

-- Independent experiment. Never insert these results into a signed record.
run_cmd do
  let expected := #[
    `Codec.Typed.Direct.agrees,
    `Codec.Typed.Direct.alloc,
    `Codec.Typed.Direct.assigns,
    `Codec.Typed.Direct.before,
    `Codec.Typed.Direct.binary,
    `Codec.Typed.Direct.call,
    `Codec.Typed.Direct.certified,
    `Codec.Typed.Direct.checked_iff,
    `Codec.Typed.Direct.checked_result,
    `Codec.Typed.Direct.complete,
    `Codec.Typed.Direct.control_iff,
    `Codec.Typed.Direct.destination,
    `Codec.Typed.Direct.direct,
    `Codec.Typed.Direct.direct_air,
    `Codec.Typed.Direct.expression_iff,
    `Codec.Typed.Direct.finishRet,
    `Codec.Typed.Direct.forgetFacts,
    `Codec.Typed.Direct.halted,
    `Codec.Typed.Direct.intermediate,
    `Codec.Typed.Direct.live_result,
    `Codec.Typed.Direct.load,
    `Codec.Typed.Direct.localFacts,
    `Codec.Typed.Direct.location,
    `Codec.Typed.Direct.loopTest,
    `Codec.Typed.Direct.needsLive,
    `Codec.Typed.Direct.never_temp,
    `Codec.Typed.Direct.place_ok,
    `Codec.Typed.Direct.preserve,
    `Codec.Typed.Direct.protect,
    `Codec.Typed.Direct.read_action,
    `Codec.Typed.Direct.read_assign,
    `Codec.Typed.Direct.read_expr,
    `Codec.Typed.Direct.read_root,
    `Codec.Typed.Direct.read_sequence,
    `Codec.Typed.Direct.remains,
    `Codec.Typed.Direct.run_action,
    `Codec.Typed.Direct.run_assign,
    `Codec.Typed.Direct.run_expr,
    `Codec.Typed.Direct.run_root,
    `Codec.Typed.Direct.run_sequence,
    `Codec.Typed.Direct.selected,
    `Codec.Typed.Direct.sequence_iff,
    `Codec.Typed.Direct.slot_injective,
    `Codec.Typed.Direct.stable_name,
    `Codec.Typed.Direct.stack,
    `Codec.Typed.Direct.store,
    `Codec.Typed.Direct.updated,
    `Codec.Typed.Direct.valid_sequence,
    `Codec.Typed.Tests.stale,
    `Codec.Typed.bridge,
    `Codec.Typed.compared,
    `Codec.Typed.completeLayout,
    `Codec.Typed.compose,
    `Codec.Typed.connected,
    `Codec.Typed.covers,
    `Codec.Typed.decoder,
    `Codec.Typed.dispatch_pair,
    `Codec.Typed.encoder,
    `Codec.Typed.endpoint,
    `Codec.Typed.everyCut,
    `Codec.Typed.everyStep,
    `Codec.Typed.fewer,
    `Codec.Typed.gained,
    `Codec.Typed.graph0,
    `Codec.Typed.graph1,
    `Codec.Typed.graph2,
    `Codec.Typed.graph3,
    `Codec.Typed.helper_result,
    `Codec.Typed.holdStore,
    `Codec.Typed.holdWrite,
    `Codec.Typed.holds_empty,
    `Codec.Typed.inert,
    `Codec.Typed.inference,
    `Codec.Typed.instLawfulBEqKey,
    `Codec.Typed.instReflBEqKey,
    `Codec.Typed.installed,
    `Codec.Typed.invalidate,
    `Codec.Typed.launch,
    `Codec.Typed.learned,
    `Codec.Typed.lineCut,
    `Codec.Typed.linked,
    `Codec.Typed.lit,
    `Codec.Typed.merged,
    `Codec.Typed.move,
    `Codec.Typed.nextStep,
    `Codec.Typed.operation,
    `Codec.Typed.paired,
    `Codec.Typed.pairs,
    `Codec.Typed.positive,
    `Codec.Typed.preserve,
    `Codec.Typed.refusal,
    `Codec.Typed.returns_iff,
    `Codec.Typed.safe,
    `Codec.Typed.same,
    `Codec.Typed.same_helper,
    `Codec.Typed.scalar,
    `Codec.Typed.statementFacts,
    `Codec.Typed.still,
    `Codec.Typed.successful,
    `Codec.Typed.survives,
    `Codec.Typed.tables,
    `Codec.Typed.valid_truth,
    `Codec.Typed.verify,
    `Codec.Typed.well_formed,
    `Codec.Typed.whenTrue]
  let env ← getEnv
  let mut actual := #[]
  for (name, info) in env.constants.toList do
    if (`Codec.Typed).isPrefixOf name && !name.isInternal then
      match info with
      | .axiomInfo _ => throwError "Unexpected typed codec axiom {name}"
      | .thmInfo _ =>
        if (← findDeclarationRanges? name).isSome && !(← isProjectionFn name) then
          actual := actual.push name
      | _ => pure ()
  unless actual.size == expected.size && expected.all actual.contains && actual.all expected.contains do
    throwError "Unexpected typed codec theorem inventory {actual}"
  for name in expected do
    let some info := env.find? name | throwError "Missing theorem {name}"
    logInfo m!"Statement {name} : {info.type}"
    let axioms ← collectAxioms name
    for dep in axioms do
      unless #[`propext, `Quot.sound, `Classical.choice].contains dep do
        throwError "Unexpected assumption {dep} in {name}"
    IO.println s!"Audited {name} {axioms}"
