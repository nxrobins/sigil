import SourceCore.Controls
import SourceCore.Reach

open Lean

-- Audit every declared source theorem, including the three exact frame
-- witnesses. Reconstruct assumption closure through the full checked
-- environment as well as reporting Lean's per-import summaries.
run_cmd do
  let allowed := #[`propext, `Quot.sound, `Classical.choice]
  let expected := #[
    `SourceCore.scanned, `SourceCore.recovered, `SourceCore.lex_iff,
    `SourceCore.unambiguous, `SourceCore.fits, `SourceCore.coverage,
    `SourceCore.derives, `SourceCore.parses, `SourceCore.accepts_iff,
    `SourceCore.determined, `SourceCore.arithmetic_unique, `SourceCore.value_unique,
    `SourceCore.statements_unique, `SourceCore.unique_tokens, `SourceCore.sound,
    `SourceCore.elaborated, `SourceCore.resolved, `SourceCore.be_length,
    `SourceCore.be_roundtrip, `SourceCore.frames_unique, `SourceCore.unique,
    `SourceCore.scalar_roundtrip, `SourceCore.encoding, `SourceCore.pinned,
    `SourceCore.identical, `SourceCore.checked, `SourceCore.checked_record,
    `SourceCore.invocation, `SourceCore.returned, `SourceCore.result,
    `SourceCore.agrees_iff, `SourceCore.exact_result, `SourceCore.exhausted,
    `SourceCore.frame_echo, `SourceCore.frame_line, `SourceCore.frame_advance,
    `SourceCore.source_echo, `SourceCore.bound_echo, `SourceCore.source_line,
    `SourceCore.bound_line, `SourceCore.source_advance, `SourceCore.bound_advance,
    `SourceCore.result_echo, `SourceCore.result_line, `SourceCore.result_advance]
  let env ← getEnv
  let mut actual := #[]
  for (name, info) in env.constants.toList do
    if (`SourceCore).isPrefixOf name && !name.isInternal then
      match info with
      | .axiomInfo _ => throwError "Unexpected source axiom {name}"
      | .thmInfo _ =>
        if (← findDeclarationRanges? name).isSome && !(← isProjectionFn name) then
          actual := actual.push name
      | _ => pure ()
  unless actual.size == expected.size && expected.all actual.contains do
    throwError "Unexpected source theorem inventory {actual}"
  for name in expected do
    let some info := env.find? name | throwError "Missing theorem {name}"
    logInfo m!"Statement {name} : {info.type}"
    let axioms ← collectAxioms name
    for dep in axioms do
      unless allowed.contains dep do
        throwError "Unexpected assumption {dep} in {name}"
    IO.println s!"Audited {name} {axioms}"
  IO.print (← SourceAudit.closures env expected allowed)
