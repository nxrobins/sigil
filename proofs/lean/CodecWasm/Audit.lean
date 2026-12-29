import Lean
import CodecWasm.Controls

open Lean

-- Independent experiment. Never insert these results into a signed record.
run_cmd do
  let expected := #[
    `CodecWasm.Span.join,
    `CodecWasm.Tests.short_exact,
    `CodecWasm.action_progress,
    `CodecWasm.admin_step,
    `CodecWasm.advance_walk,
    `CodecWasm.alloc_page,
    `CodecWasm.allocate,
    `CodecWasm.arguments,
    `CodecWasm.arithmetic,
    `CodecWasm.atTarget,
    `CodecWasm.at_block,
    `CodecWasm.between,
    `CodecWasm.block_ok,
    `CodecWasm.bound_iff,
    `CodecWasm.branch_progress,
    `CodecWasm.calls,
    `CodecWasm.cell_empty,
    `CodecWasm.cell_update,
    `CodecWasm.change_slot,
    `CodecWasm.checked,
    `CodecWasm.checked_code,
    `CodecWasm.code_cons,
    `CodecWasm.coherent,
    `CodecWasm.compose,
    `CodecWasm.conditional,
    `CodecWasm.copy,
    `CodecWasm.debit,
    `CodecWasm.division,
    `CodecWasm.duration,
    `CodecWasm.effect_ok,
    `CodecWasm.emitted,
    `CodecWasm.eventually,
    `CodecWasm.exactWord,
    `CodecWasm.exact_image,
    `CodecWasm.exact_launch,
    `CodecWasm.execution,
    `CodecWasm.exists_link,
    `CodecWasm.exitFrame,
    `CodecWasm.exit_small,
    `CodecWasm.exit_sound,
    `CodecWasm.export_bytes,
    `CodecWasm.extract_ok,
    `CodecWasm.finite,
    `CodecWasm.fits_at,
    `CodecWasm.forward,
    `CodecWasm.frame_safe,
    `CodecWasm.function_bytes,
    `CodecWasm.future,
    `CodecWasm.halted,
    `CodecWasm.halts,
    `CodecWasm.header_bytes,
    `CodecWasm.helper_prefix,
    `CodecWasm.identical,
    `CodecWasm.image_store,
    `CodecWasm.implicit_point,
    `CodecWasm.initial_locals,
    `CodecWasm.initial_store,
    `CodecWasm.initialized,
    `CodecWasm.input_frame,
    `CodecWasm.installation,
    `CodecWasm.invalidate,
    `CodecWasm.invoke,
    `CodecWasm.launch_exact,
    `CodecWasm.less,
    `CodecWasm.link_at,
    `CodecWasm.literal,
    `CodecWasm.load,
    `CodecWasm.load_page,
    `CodecWasm.local_read,
    `CodecWasm.loop_test,
    `CodecWasm.minus,
    `CodecWasm.module_bytes,
    `CodecWasm.monotone,
    `CodecWasm.narrow,
    `CodecWasm.no_trap,
    `CodecWasm.nonmatching,
    `CodecWasm.nonnegative,
    `CodecWasm.one_atom,
    `CodecWasm.one_block,
    `CodecWasm.op_small,
    `CodecWasm.ordered,
    `CodecWasm.origin,
    `CodecWasm.outcome,
    `CodecWasm.paired,
    `CodecWasm.parse_exact,
    `CodecWasm.prefixes,
    `CodecWasm.prepared,
    `CodecWasm.progress,
    `CodecWasm.read_local,
    `CodecWasm.returns,
    `CodecWasm.reverse_cut,
    `CodecWasm.round_trip,
    `CodecWasm.sameStore,
    `CodecWasm.scalar,
    `CodecWasm.secure,
    `CodecWasm.segment_sound,
    `CodecWasm.segments,
    `CodecWasm.set_value,
    `CodecWasm.shared_bytes,
    `CodecWasm.single,
    `CodecWasm.slice,
    `CodecWasm.sound,
    `CodecWasm.start,
    `CodecWasm.store,
    `CodecWasm.store_page,
    `CodecWasm.stream_bytes,
    `CodecWasm.sync_end,
    `CodecWasm.targets,
    `CodecWasm.terminal,
    `CodecWasm.type_bytes,
    `CodecWasm.typed_tools,
    `CodecWasm.unconditional,
    `CodecWasm.unique,
    `CodecWasm.validPointer,
    `CodecWasm.validation,
    `CodecWasm.visible,
    `CodecWasm.widen,
    `CodecWasm.within_block]
  let env ← getEnv
  let mut actual := #[]
  for (name, info) in env.constants.toList do
    if (`CodecWasm).isPrefixOf name && !name.isInternal then
      match info with
      | .axiomInfo _ => throwError "Unexpected codec Wasm axiom {name}"
      | .thmInfo _ =>
        if (← findDeclarationRanges? name).isSome && !(← isProjectionFn name) then
          actual := actual.push name
      | _ => pure ()
  unless actual.size == expected.size && expected.all actual.contains && actual.all expected.contains do
    throwError "Unexpected codec Wasm theorem inventory {actual}"
  for name in expected do
    let some info := env.find? name | throwError "Missing theorem {name}"
    logInfo m!"Statement {name} : {info.type}"
    let axioms ← collectAxioms name
    for dep in axioms do
      unless #[`propext, `Quot.sound, `Classical.choice].contains dep do
        throwError "Unexpected assumption {dep} in {name}"
    IO.println s!"Audited {name} {axioms}"
