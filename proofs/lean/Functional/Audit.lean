import Lean
import Functional.Pilot.Reject

open Lean

-- Report the union of all transitive dependencies once as a graph. The
-- type alone would omit dependencies in opaque definitions and proofs.
private partial def reportEdges (env : Environment) (pending : List Name)
    (seen : Std.HashSet Name := {}) : IO Unit := do
  match pending with
  | [] => pure ()
  | name :: rest =>
    if seen.contains name then
      reportEdges env rest seen
    else
      let some info := env.find? name | throw (IO.userError s!"Missing dependency {name}")
      let deps := info.type.getUsedConstants ++
        ((info.value? true).map Expr.getUsedConstants).getD #[]
      let row := (name.toString, deps.toList.eraseDups.map Name.toString)
      IO.println s!"GRAPH {Json.compress (toJson row)}"
      reportEdges env (deps.toList ++ rest) (seen.insert name)

-- This is independent from LambdaSigil's theorem census. Adding a theorem
-- requires an explicit manifest change, and every dependency is audited.
run_cmd do
  let env ← Lean.getEnv
  let expected := #[
    `Functional.entry_exists, `Functional.checked_operation, `Functional.decoder_sound,
    `Functional.decode_encoding, `Functional.decode_unique, `Functional.read_initialized, `Functional.read_owned,
    `Functional.valid_launch, `Functional.launch_exists, `Functional.step_iff,
    `Functional.deterministic, `Functional.progress, `Functional.loop_refuses_before_transfer,
    `Functional.exec_preserves, `Functional.step_preserves, `Functional.run_preserves,
    `Functional.exec_accounted, `Functional.all_prefixes_accounted,
    `Functional.Pilot.packed_exact, `Functional.Pilot.packed_output,
    `Functional.Pilot.echo_decodes, `Functional.Pilot.echo_steps,
    `Functional.Pilot.echo_correct,
    `Functional.Pilot.conditions_sound, `Functional.Pilot.checked,
    `Functional.Pilot.sequence, `Functional.Pilot.after,
    `Functional.Pilot.signed_small, `Functional.Pilot.lt_small,
    `Functional.Pilot.byte_equal, `Functional.Pilot.read_at,
    `Functional.Pilot.firstLF_bound, `Functional.Pilot.before_first,
    `Functional.Pilot.found, `Functional.Pilot.reach,
    `Functional.Pilot.enough_steps, `Functional.Pilot.success_output,
    `Functional.Pilot.scan_sound, `Functional.Pilot.initial_point,
    `Functional.Pilot.enter_line, `Functional.Pilot.unpaid_line,
    `Functional.Pilot.header_step, `Functional.Pilot.eof_line,
    `Functional.Pilot.load_rule, `Functional.Pilot.read_step,
    `Functional.Pilot.test_step, `Functional.Pilot.back_step,
    `Functional.Pilot.advance_line, `Functional.Pilot.hit_step,
    `Functional.Pilot.hit_line, `Functional.Pilot.line_wf,
    `Functional.Pilot.line_correct, `Functional.Pilot.verifiedLine_sound,
    `Functional.Pilot.checkLine_sound, `Functional.Pilot.line_decodes,
    `Functional.Pilot.line_accepts, `Functional.Pilot.counterexample_sound,
    `Functional.Pilot.refuted, `Functional.Pilot.bad_run,
    `Functional.Pilot.wrong_rejected, `Functional.Pilot.wrong_images_distinct,
    `Functional.Pilot.wrong_image_rejected, `Functional.Pilot.no_diagnostic_ops,
    `Functional.Pilot.stalled_prefix]
  let mut seen := #[]
  for (name, info) in env.constants.toList do
    if (`Functional).isPrefixOf name && !name.isInternal then
      match info with
      | .axiomInfo _ => throwError "Unexpected functional axiom {name}"
      | .thmInfo _ =>
        if (← findDeclarationRanges? name).isSome && !(← isProjectionFn name) then
          seen := seen.push name
      | _ => pure ()
  unless seen.size == expected.size && expected.all seen.contains do
    throwError "Changed functional theorem census {seen}"
  for name in expected do
    let some info := env.find? name | throwError "Missing theorem {name}"
    logInfo m!"Statement {name} : {info.type}"
    let axioms ← collectAxioms name
    for dep in axioms do
      unless #[`propext, `Quot.sound, `Classical.choice].contains dep do
        throwError "Unexpected assumption {dep} in {name}"
    IO.println s!"Audited {name} {axioms}"
  reportEdges env expected.toList
