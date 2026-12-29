import Lean
import BufferTyped.Controls

open Lean

-- Independent experiment. Never insert these results into a signed record.
run_cmd do
  let expected := #[`BufferTyped.seeded, `BufferTyped.installed, `BufferTyped.scalar_sound,
    `BufferTyped.scalars_sound, `BufferTyped.kept, `BufferTyped.rebind,
    `BufferTyped.bind_result, `BufferTyped.pure_sound, `BufferTyped.last_sound,
    `BufferTyped.action_sound, `BufferTyped.landed, `BufferTyped.transfer_sound,
    `BufferTyped.verification_sound, `BufferTyped.linked, `BufferTyped.block_sound,
    `BufferTyped.sync, `BufferTyped.simulation, `BufferTyped.scopes,
    `BufferTyped.validated, `BufferTyped.refine_more, `BufferTyped.guard_truth,
    `BufferTyped.safe_source, `BufferTyped.unaffected, `BufferTyped.clean_actions,
    `BufferTyped.widen, `BufferTyped.resume_context, `BufferTyped.pop_context,
    `BufferTyped.current_clean, `BufferTyped.current_truth, `BufferTyped.dispatch_tracks,
    `BufferTyped.tracking_step, `BufferTyped.step_next, `BufferTyped.path_invariant,
    `BufferTyped.path_truth, `BufferTyped.aligned_view, `BufferTyped.paired_view,
    `BufferTyped.forward, `BufferTyped.silent_prefix, `BufferTyped.backward,
    `BufferTyped.before_control, `BufferTyped.raw_prefix, `BufferTyped.after_debit,
    `BufferTyped.metered_prefix, `BufferTyped.every_prefix, `BufferTyped.deterministic_cursor,
    `BufferTyped.inactive, `BufferTyped.same_run, `BufferTyped.correspond,
    `BufferTyped.from_source, `BufferTyped.from_air, `BufferTyped.safe_view,
    `BufferTyped.statement, `BufferTyped.returned, `BufferTyped.denied,
    `BufferTyped.completion, `BufferTyped.selected, `BufferTyped.unambiguous,
    `BufferTyped.sound, `BufferTyped.refresh_eq, `BufferTyped.cached_eq]
  let env ← getEnv
  let mut actual := #[]
  for (name, info) in env.constants.toList do
    if (`BufferTyped).isPrefixOf name && !name.isInternal then
      match info with
      | .axiomInfo _ => throwError "Unexpected typed buffer axiom {name}"
      | .thmInfo _ =>
        if (← findDeclarationRanges? name).isSome && !(← isProjectionFn name) then
          actual := actual.push name
      | _ => pure ()
  unless actual.size == expected.size && expected.all actual.contains do
    throwError "Unexpected typed buffer theorem inventory {actual}"
  for name in expected do
    let some info := env.find? name | throwError "Missing theorem {name}"
    logInfo m!"Statement {name} : {info.type}"
    let axioms ← collectAxioms name
    for dep in axioms do
      unless #[`propext, `Quot.sound, `Classical.choice].contains dep do
        throwError "Unexpected assumption {dep} in {name}"
    IO.println s!"Audited {name} {axioms}"
