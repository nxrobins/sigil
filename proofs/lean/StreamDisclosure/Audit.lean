import Evidence
import SourceCore.Reach

open Lean

private def allowed : Array Name := #[`Classical.choice,`Quot.sound,`propext]

-- Use checked declarations, including opaque bodies, constructors and
-- recursor families. Sort the direct uses for deterministic replay.
set_option maxHeartbeats 300000000
set_option maxRecDepth 16384
set_option pp.fullNames true
set_option pp.universes true

run_cmd do
  let env ← getEnv
  let mut roots : Array Name := #[]
  for (n,d) in env.constants.toList do
    if (#[`CsvRead,`StreamLine,`FileWrite,`KeyValue,`HostSources,`HttpHost,`HostEffects,
        `ReadRuntime,`ReadHelpers,`ReadStartup,`ReadProvider,`ReadDisclosure,`HostOperations,`WriteIdentity,`WriteShim,`KvIdentity,`KvShim,`SourceShim,`HttpWatch,`HttpExchange,`HttpBody,`HttpShim,`DirectoryHost,`DigestHost,`SolverHost,`RuntimeImports,`StreamBudget,`StreamController,`StreamCursor,`StreamDisclosure] :
        Array Name).any (·.isPrefixOf n) && !n.isInternal then
      if let .axiomInfo _ := d then throwError "unexpected axiom {n}"
      if let .thmInfo _ := d then
        if (← findDeclarationRanges? n).isSome && !(← isProjectionFn n) then
          roots := roots.push n
  unless roots.size == 2227 do throwError "wrong theorem count {roots.size}"
  let statements ← IO.FS.Handle.mk "delivery-statements.jsonl" .write
  let first ← IO.FS.Handle.mk "delivery-first-dependencies.jsonl" .write
  let last ← IO.FS.Handle.mk "delivery-last-dependencies.jsonl" .write
  for n in roots.qsort Name.lt do
    let some (.thmInfo th) := env.checked.get.find? n | throwError "missing theorem {n}"
    let axioms ← collectAxioms n
    unless axioms.all allowed.contains do throwError "unexpected assumption {n} {axioms}"
    let ty ← Elab.Command.liftTermElabM do Meta.ppExpr th.type
    statements.putStrLn (toJson (n.toString,ty.pretty 240,axioms.map Name.toString)).compress
  let mut work := roots.toList
  let mut seen : Std.HashSet Name := {}
  while !work.isEmpty do
    let n := work.head!
    work := work.tail!
    unless seen.contains n do
      seen := seen.insert n
      let some info := env.checked.get.find? n | throwError "missing declaration {n}"
      let ax := match info with | .axiomInfo _ => true | _ => false
      if ax && !allowed.contains n then throwError "unexpected dependency {n}"
      let deps := info.getUsedConstantsAsSet.toArray.qsort Name.lt
      let graph := if seen.size ≤ 11140 then first else last
      graph.putStrLn (toJson (n.toString,ax,deps.map Name.toString)).compress
      work := deps.toList ++ work
  let closed ← SourceAudit.closures env roots allowed
  IO.FS.writeFile "delivery-closures.jsonl" closed
  statements.flush
  first.flush
  last.flush
  IO.println s!"Audited {roots.size} theorems and {seen.size} declarations"
