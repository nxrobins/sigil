import Lean
import Codec.Controls

open Lean

-- Independent experiment. Never insert these results into a signed record.
run_cmd do
  let expected := #[
    `Codec.Air.act_ok,
    `Codec.Air.agree,
    `Codec.Air.allocation,
    `Codec.Air.callee,
    `Codec.Air.checked,
    `Codec.Air.comparison,
    `Codec.Air.coupled_block,
    `Codec.Air.coupled_finish,
    `Codec.Air.coupled_op,
    `Codec.Air.coupled_ops,
    `Codec.Air.coupled_run,
    `Codec.Air.coupled_step,
    `Codec.Air.cuts,
    `Codec.Air.every_prefix,
    `Codec.Air.extra,
    `Codec.Air.fast_eq,
    `Codec.Air.finish_ok,
    `Codec.Air.first_unpaid,
    `Codec.Air.fixed,
    `Codec.Air.inject_one,
    `Codec.Air.inserted,
    `Codec.Air.link,
    `Codec.Air.no_charge,
    `Codec.Air.no_reuse,
    `Codec.Air.operations,
    `Codec.Air.ops_ok,
    `Codec.Air.paid,
    `Codec.Air.paid_ok,
    `Codec.Air.past,
    `Codec.Air.prefix_block,
    `Codec.Air.refresh_eq,
    `Codec.Air.refused_first,
    `Codec.Air.run_ok,
    `Codec.Air.same_block,
    `Codec.Air.same_run,
    `Codec.Air.same_step,
    `Codec.Air.sound,
    `Codec.Air.step_ok,
    `Codec.Air.substitution,
    `Codec.Air.sufficient,
    `Codec.Air.summary_ok,
    `Codec.Air.well_formed,
    `Codec.Air.written,
    `Codec.Block.complete,
    `Codec.Block.correct,
    `Codec.Block.encode_correct,
    `Codec.Block.length_check,
    `Codec.Block.read_one,
    `Codec.Block.read_three,
    `Codec.Block.read_two,
    `Codec.Block.scan_eq,
    `Codec.Block.sound,
    `Codec.Stream.arithmetic,
    `Codec.Stream.clean_one,
    `Codec.Stream.clean_two,
    `Codec.Stream.correct,
    `Codec.Stream.encode_correct,
    `Codec.Stream.ended,
    `Codec.Stream.r1,
    `Codec.Stream.r16,
    `Codec.Stream.r4,
    `Codec.Stream.r64,
    `Codec.Stream.same,
    `Codec.Stream.waiting,
    `Codec.accepted,
    `Codec.block_map,
    `Codec.capacity,
    `Codec.contract,
    `Codec.decoders,
    `Codec.deterministic,
    `Codec.encoders,
    `Codec.fits,
    `Codec.inverse,
    `Codec.length,
    `Codec.malformed,
    `Codec.octets,
    `Codec.one_eq,
    `Codec.pack,
    `Codec.pad,
    `Codec.parts,
    `Codec.real_symbol,
    `Codec.rebuild,
    `Codec.rebuild_one,
    `Codec.rebuild_three,
    `Codec.rebuild_two,
    `Codec.recover,
    `Codec.roundtrip,
    `Codec.sextets,
    `Codec.shape,
    `Codec.split,
    `Codec.stream_map,
    `Codec.symbol,
    `Codec.tagged,
    `Codec.three_eq,
    `Codec.two_eq,
    `Codec.unique,
    `Codec.unpack,
    `Codec.unpadded,
    `Codec.width]
  let env ← getEnv
  let mut actual := #[]
  for (name, info) in env.constants.toList do
    if (`Codec).isPrefixOf name && !name.isInternal then
      match info with
      | .axiomInfo _ => throwError "Unexpected codec axiom {name}"
      | .thmInfo _ =>
        if (← findDeclarationRanges? name).isSome && !(← isProjectionFn name) then
          actual := actual.push name
      | _ => pure ()
  unless actual.size == expected.size && expected.all actual.contains && actual.all expected.contains do
    throwError "Unexpected codec theorem inventory {actual}"
  for name in expected do
    let some info := env.find? name | throwError "Missing theorem {name}"
    logInfo m!"Statement {name} : {info.type}"
    let axioms ← collectAxioms name
    for dep in axioms do
      unless #[`propext, `Quot.sound, `Classical.choice].contains dep do
        throwError "Unexpected assumption {dep} in {name}"
    IO.println s!"Audited {name} {axioms}"
