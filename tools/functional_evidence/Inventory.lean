import Concrete

open Lean

-- Exact type checks on all three generated declarations. In particular the
-- premise is verification of the same record as the conclusion uses.
example (h : Functional.Wasm.Binding.verify record_echo = true) :
    WorkerStream.AtService endpoint_echo record_echo ephemeralHost := service_echo h
example (h : Functional.Wasm.Binding.verify record_line = true) :
    WorkerStream.AtService endpoint_line record_line ephemeralHost := service_line h
example (h : Functional.Wasm.Binding.verify record_advance = true) :
    WorkerStream.AtService endpoint_advance record_advance ephemeralHost := service_advance h

private def services : Array Name := #[`service_echo,`service_line,`service_advance]
private def allowed : Array Name := #[`Classical.choice,`Quot.sound,`propext]

-- Use checked declarations, including opaque bodies, constructors and
-- recursor families. Sort the direct uses for deterministic replay.
set_option maxHeartbeats 50000000
set_option maxRecDepth 16384
set_option pp.fullNames true
set_option pp.universes true

run_cmd do
  let env ← getEnv
  let mut roots := services
  for (n,d) in env.constants.toList do
    if #[`WorkerReply,`WorkerRequest,`WorkerStream].any (·.isPrefixOf n) && !n.isInternal then
      if let .axiomInfo _ := d then throwError "unexpected axiom {n}"
      if let .thmInfo _ := d then
        if (← findDeclarationRanges? n).isSome && !(← isProjectionFn n) then
          roots := roots.push n
  unless roots.size == 147 do throwError "wrong root count {roots.size}"
  let statements ← IO.FS.Handle.mk "statements.jsonl" .write
  let graph ← IO.FS.Handle.mk "dependencies.jsonl" .write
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
      graph.putStrLn (toJson (n.toString,ax,deps.map Name.toString)).compress
      work := deps.toList ++ work
  statements.flush
  graph.flush
  IO.println s!"Audited {roots.size} theorems and {seen.size} declarations"
