import Lean
import CodecDecode.Controls

open Lean

-- Independent experiment. Never insert these results into a signed record.
run_cmd do
  let expected := #[
    `Codec.Decoders.Travel.reject,
    `Codec.Decoders.Travel.thenGo,
    `Codec.Decoders.afterEnd,
    `Codec.Decoders.afterPad,
    `Codec.Decoders.allCuts,
    `Codec.Decoders.bEntry,
    `Codec.Decoders.badA,
    `Codec.Decoders.badB,
    `Codec.Decoders.before,
    `Codec.Decoders.blockGuard,
    `Codec.Decoders.blockLoop,
    `Codec.Decoders.blockRun,
    `Codec.Decoders.check1,
    `Codec.Decoders.check2,
    `Codec.Decoders.check3,
    `Codec.Decoders.check4,
    `Codec.Decoders.check5,
    `Codec.Decoders.compose,
    `Codec.Decoders.cons_map,
    `Codec.Decoders.contractResult,
    `Codec.Decoders.debits,
    `Codec.Decoders.decodes,
    `Codec.Decoders.deliver,
    `Codec.Decoders.endB,
    `Codec.Decoders.err17,
    `Codec.Decoders.err18,
    `Codec.Decoders.err23,
    `Codec.Decoders.errorTag,
    `Codec.Decoders.exactResult,
    `Codec.Decoders.exactTime,
    `Codec.Decoders.firstPair,
    `Codec.Decoders.firstTwo,
    `Codec.Decoders.four_reads,
    `Codec.Decoders.fours,
    `Codec.Decoders.group1,
    `Codec.Decoders.group2,
    `Codec.Decoders.group3,
    `Codec.Decoders.guardPlan,
    `Codec.Decoders.hiddenData,
    `Codec.Decoders.initial,
    `Codec.Decoders.invalidCode,
    `Codec.Decoders.notPad,
    `Codec.Decoders.octet,
    `Codec.Decoders.ok29,
    `Codec.Decoders.ok6,
    `Codec.Decoders.onward,
    `Codec.Decoders.pad16,
    `Codec.Decoders.pad2,
    `Codec.Decoders.pad4,
    `Codec.Decoders.page,
    `Codec.Decoders.paid,
    `Codec.Decoders.preB,
    `Codec.Decoders.preS,
    `Codec.Decoders.predict,
    `Codec.Decoders.recvLoop,
    `Codec.Decoders.resetTag,
    `Codec.Decoders.sameResult,
    `Codec.Decoders.setup_aux,
    `Codec.Decoders.setup_eq,
    `Codec.Decoders.shift,
    `Codec.Decoders.shortB,
    `Codec.Decoders.startB,
    `Codec.Decoders.startS,
    `Codec.Decoders.stopped,
    `Codec.Decoders.stops,
    `Codec.Decoders.store1,
    `Codec.Decoders.store2,
    `Codec.Decoders.store3,
    `Codec.Decoders.streamGuard,
    `Codec.Decoders.streamRun,
    `Codec.Decoders.trailing,
    `Codec.Decoders.unpaid,
    `Codec.Decoders.verify,
    `Codec.Decoders.visibleTag,
    `Codec.Decoders.wrongPad]
  let env ← getEnv
  let mut actual := #[]
  for (name, info) in env.constants.toList do
    if (`Codec.Decoders).isPrefixOf name && !name.isInternal then
      match info with
      | .axiomInfo _ => throwError "Unexpected decoder axiom {name}"
      | .thmInfo _ =>
        if (← findDeclarationRanges? name).isSome && !(← isProjectionFn name) then
          actual := actual.push name
      | _ => pure ()
  unless actual.size == expected.size && expected.all actual.contains && actual.all expected.contains do
    throwError "Unexpected decoder theorem inventory {actual}"
  for name in expected do
    let some info := env.find? name | throwError "Missing theorem {name}"
    logInfo m!"Statement {name} : {info.type}"
    let axioms ← collectAxioms name
    for dep in axioms do
      unless #[`propext, `Quot.sound, `Classical.choice].contains dep do
        throwError "Unexpected assumption {dep} in {name}"
    IO.println s!"Audited {name} {axioms}"
