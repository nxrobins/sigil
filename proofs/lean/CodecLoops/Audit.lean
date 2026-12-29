import Lean
import CodecLoops.Controls

open Lean

-- Independent experiment. Never insert these results into a signed record.
run_cmd do
  let expected := #[
    `Codec.Loops.Streaming.double,
    `Codec.Loops.Streaming.first,
    `Codec.Loops.Streaming.firstTwo,
    `Codec.Loops.Streaming.fullGroup,
    `Codec.Loops.Streaming.group,
    `Codec.Loops.Streaming.padOne,
    `Codec.Loops.Streaming.padTwo,
    `Codec.Loops.Streaming.partialGroup,
    `Codec.Loops.Streaming.single,
    `Codec.Loops.Streaming.start,
    `Codec.Loops.Streaming.stop,
    `Codec.Loops.Triples.double,
    `Codec.Loops.Triples.group,
    `Codec.Loops.Triples.single,
    `Codec.Loops.Triples.start,
    `Codec.Loops.Triples.stop,
    `Codec.Loops.add_ok,
    `Codec.Loops.at_return,
    `Codec.Loops.begin_loop,
    `Codec.Loops.binary,
    `Codec.Loops.blockCut,
    `Codec.Loops.bounds,
    `Codec.Loops.cellLen,
    `Codec.Loops.cellSnoc,
    `Codec.Loops.charge_ok,
    `Codec.Loops.clock_eq,
    `Codec.Loops.combine,
    `Codec.Loops.complete_but_hidden,
    `Codec.Loops.complete_order,
    `Codec.Loops.concat_suffix,
    `Codec.Loops.consume,
    `Codec.Loops.contiguous,
    `Codec.Loops.cut_aligned,
    `Codec.Loops.empty,
    `Codec.Loops.encode_loop,
    `Codec.Loops.encodes,
    `Codec.Loops.every_cut,
    `Codec.Loops.exhausted,
    `Codec.Loops.expose_fold,
    `Codec.Loops.expose_op,
    `Codec.Loops.exposes,
    `Codec.Loops.final_step,
    `Codec.Loops.first_debit,
    `Codec.Loops.fold_align,
    `Codec.Loops.funded,
    `Codec.Loops.get,
    `Codec.Loops.halted,
    `Codec.Loops.implements_format,
    `Codec.Loops.last,
    `Codec.Loops.lastBlock,
    `Codec.Loops.later,
    `Codec.Loops.limits,
    `Codec.Loops.logged,
    `Codec.Loops.lookup,
    `Codec.Loops.lower_output,
    `Codec.Loops.memory_op,
    `Codec.Loops.memory_ops,
    `Codec.Loops.memory_prefix,
    `Codec.Loops.memory_refused,
    `Codec.Loops.memory_run,
    `Codec.Loops.memory_step,
    `Codec.Loops.memory_term,
    `Codec.Loops.never_failed,
    `Codec.Loops.next,
    `Codec.Loops.offset,
    `Codec.Loops.on_time,
    `Codec.Loops.one,
    `Codec.Loops.one_short,
    `Codec.Loops.operation,
    `Codec.Loops.order,
    `Codec.Loops.ordered,
    `Codec.Loops.pack_ok,
    `Codec.Loops.paid_one,
    `Codec.Loops.push,
    `Codec.Loops.push_suffix,
    `Codec.Loops.read_order,
    `Codec.Loops.recover,
    `Codec.Loops.residue,
    `Codec.Loops.result_iff,
    `Codec.Loops.runTrace,
    `Codec.Loops.same_result,
    `Codec.Loops.shorter,
    `Codec.Loops.size,
    `Codec.Loops.sizes,
    `Codec.Loops.takeCells,
    `Codec.Loops.terminator,
    `Codec.Loops.then_align,
    `Codec.Loops.trace_shape,
    `Codec.Loops.traced,
    `Codec.Loops.unchanged,
    `Codec.Loops.unpack,
    `Codec.Loops.unpay,
    `Codec.Loops.verify,
    `Codec.Loops.visible,
    `Codec.Loops.width_remaining,
    `Codec.Loops.width_step,
    `Codec.Loops.write_ok,
    `Codec.Loops.written,
    `Codec.Loops.written_prefix]
  let env ← getEnv
  let mut actual := #[]
  for (name, info) in env.constants.toList do
    if (`Codec.Loops).isPrefixOf name && !name.isInternal then
      match info with
      | .axiomInfo _ => throwError "Unexpected encoder axiom {name}"
      | .thmInfo _ =>
        if (← findDeclarationRanges? name).isSome && !(← isProjectionFn name) then
          actual := actual.push name
      | _ => pure ()
  unless actual.size == expected.size && expected.all actual.contains && actual.all expected.contains do
    throwError "Unexpected encoder theorem inventory {actual}"
  for name in expected do
    let some info := env.find? name | throwError "Missing theorem {name}"
    logInfo m!"Statement {name} : {info.type}"
    let axioms ← collectAxioms name
    for dep in axioms do
      unless #[`propext, `Quot.sound, `Classical.choice].contains dep do
        throwError "Unexpected assumption {dep} in {name}"
    IO.println s!"Audited {name} {axioms}"
