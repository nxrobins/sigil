import Lean
import BufferWasm.Controls

open Lean

-- Independent experiment. Never insert these results into a signed record.
run_cmd do
  let expected := #[
    `BufferWasm.Span.join,
    `BufferWasm.action_progress,
    `BufferWasm.admin_step,
    `BufferWasm.advance_walk,
    `BufferWasm.allocate,
    `BufferWasm.between,
    `BufferWasm.binary_result,
    `BufferWasm.bound_iff,
    `BufferWasm.branch_progress,
    `BufferWasm.call_exact,
    `BufferWasm.calls,
    `BufferWasm.change_slot,
    `BufferWasm.checked_code,
    `BufferWasm.code_cons,
    `BufferWasm.complete,
    `BufferWasm.compose,
    `BufferWasm.conditional,
    `BufferWasm.copy,
    `BufferWasm.effect_ok,
    `BufferWasm.entry,
    `BufferWasm.execution,
    `BufferWasm.exists_slot,
    `BufferWasm.exit_small,
    `BufferWasm.exit_sound,
    `BufferWasm.extract_ok,
    `BufferWasm.fast_eq,
    `BufferWasm.finite,
    `BufferWasm.grow_page,
    `BufferWasm.halted,
    `BufferWasm.image_store,
    `BufferWasm.initial_locals,
    `BufferWasm.initial_store,
    `BufferWasm.installation,
    `BufferWasm.launch_exact,
    `BufferWasm.literal,
    `BufferWasm.load,
    `BufferWasm.local_read,
    `BufferWasm.loop_test,
    `BufferWasm.module_bytes,
    `BufferWasm.monotone,
    `BufferWasm.narrow,
    `BufferWasm.next_state,
    `BufferWasm.no_trap,
    `BufferWasm.one_atom,
    `BufferWasm.one_block,
    `BufferWasm.only_bytes,
    `BufferWasm.op_small,
    `BufferWasm.operation,
    `BufferWasm.ordered,
    `BufferWasm.outcome,
    `BufferWasm.parse_exact,
    `BufferWasm.partial_span,
    `BufferWasm.payment,
    `BufferWasm.prefix_explained,
    `BufferWasm.prepared,
    `BufferWasm.progress,
    `BufferWasm.protected_prefix,
    `BufferWasm.reached,
    `BufferWasm.read_page,
    `BufferWasm.refresh_eq,
    `BufferWasm.reverse_block,
    `BufferWasm.reverse_cut,
    `BufferWasm.segment_sound,
    `BufferWasm.segments,
    `BufferWasm.selected,
    `BufferWasm.set_value,
    `BufferWasm.shared_bytes,
    `BufferWasm.simulate,
    `BufferWasm.single,
    `BufferWasm.sound,
    `BufferWasm.store,
    `BufferWasm.stream_bytes,
    `BufferWasm.typed_tools,
    `BufferWasm.unconditional,
    `BufferWasm.unique,
    `BufferWasm.unique_halt,
    `BufferWasm.validation,
    `BufferWasm.verified,
    `BufferWasm.widen,
    `BufferWasm.write_page,
    `BufferWasm.zero_cut]
  let env ← getEnv
  let mut actual := #[]
  for (name, info) in env.constants.toList do
    if (`BufferWasm).isPrefixOf name && !name.isInternal then
      match info with
      | .axiomInfo _ => throwError "Unexpected allocating Wasm axiom {name}"
      | .thmInfo _ =>
        if (← findDeclarationRanges? name).isSome && !(← isProjectionFn name) then
          actual := actual.push name
      | _ => pure ()
  unless actual.size == expected.size && expected.all actual.contains && actual.all expected.contains do
    throwError "Unexpected allocating Wasm theorem inventory {actual}"
  for name in expected do
    let some info := env.find? name | throwError "Missing theorem {name}"
    logInfo m!"Statement {name} : {info.type}"
    let axioms ← collectAxioms name
    for dep in axioms do
      unless #[`propext, `Quot.sound, `Classical.choice].contains dep do
        throwError "Unexpected assumption {dep} in {name}"
    IO.println s!"Audited {name} {axioms}"
