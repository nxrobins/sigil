import Functional.Wasm.Binding

/- Run only on trusted local fixtures. No executable verdict is turned
   into a Lean proof. The concrete binding theorems retain verify = true. -/
open Functional.Wasm LambdaSigil.Combined

private def checkRun (m : Semantic.SemanticProgram) (steps : Nat) (site : UInt32) : IO Unit := do
  let entry := Witness.initial m
  let result := Semantic.runPrefix m steps entry
  let outputs := result.events.filter (·.kind == .output)
  let [event] := outputs | throw (IO.userError "expected a single output")
  unless steps > 0 && Witness.finishes m (steps-1) && event.site == site &&
      event.occurrence == .pub && (Semantic.releaseEvents result.events).isEmpty &&
      Semantic.runPrefix m (steps+11) entry == result do
    throw (IO.userError "raw execution witness")

def checkBinding (key : String) (r : Binding.Record) (steps hostOffset rootOffset : Nat)
    (prefixSite occurrenceSite : UInt32) : IO Unit := do
  let bytes := r.csir.toByteArray
  let some p := V9.decode bytes | throw (IO.userError "missing decoded program")
  let some a := V9.OccurrenceDataflowInvocation.analyze? p | throw (IO.userError "no analysis")
  unless Binding.verify r do throw (IO.userError s!"raw verification failed for {key}")
  checkRun (Semantic.semanticProgramOf p.base) steps prefixSite
  checkRun (V9.OccurrenceKernel.rawSemanticProgram p a) steps occurrenceSite

  -- Change the first flow from Public → Public to SecretCT → Public.
  -- A declaration-only check still succeeds. Production verification must fail.
  let bad := bytes.set! 13 3
  unless (V9.decode bad).isSome && V9.OccurrenceKernel.verifyBytes bad != 0 &&
      !Binding.verify {r with csir := bad.data.toList} do
    throw (IO.userError "missing policy refusal")
  -- Valid production checks can describe another host or an unrelated export.
  for offset in [hostOffset,rootOffset] do
    let changed := bytes.set! offset 120
    let some other := V9.decode changed | throw (IO.userError "declaration failed")
    unless other.base == p.base && V9.OccurrenceKernel.verifyBytes changed == 0 &&
        !Binding.interface r.host other && !Binding.verify {r with csir := changed.data.toList} do
      throw (IO.userError "missing host or export refusal")
  IO.println s!"Raw {key} steps {steps} sites {prefixSite}/{occurrenceSite}, three refusals"
