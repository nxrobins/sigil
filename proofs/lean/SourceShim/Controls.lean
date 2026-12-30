import SourceShim.Samples

namespace SourceShim.Controls
open HostSources
open Samples (settings input signalJson enabled log)
open Lean (Json toJson)

def allow : Review := ⟨.allow,.allow,.allow,.allow,.allow⟩

def packets : List Invocation :=
  let c := fun g w => Invocation.mk .clock g (input 0) 0 w {} {}
  let r := fun g n s => Invocation.mk .draw g (input n) n none {} s
  let twice := fun g u v => Invocation.mk .next g (input 3) 3 none u v
  let live : Grants := {random := [none],time := [none]}
  let one : Service := {entropy := .data [99]}
  let three : Service := {entropy := .data [11,22,33]}
  let setFail : Service := {entropy := three.entropy, resource := {canBump := false}}
  let copyFail : Service := {entropy := three.entropy, resource := {canCopy := false}}
  [c {} none,c (settings 1) none,c live none,c live (some (2^63)),c live (some (2^64+7)),
   r {} 0 {},r (settings 1) 0 {},r live 0 {},r (settings 1) 65537 {},r live 65537 {},
   r live 3 {entropy := .error 2},r live 3 one,r live 3 {entropy := .data [1,2,3,4]},
   r (settings 2) 3 setFail,r live 3 copyFail,r (settings 3) 3 {},r live 3 three,
   r (settings 1) 32257 {resource := {budget := 65539}},
   twice {} {} {},twice (settings 1) {} {},twice (settings 2) copyFail {},
   twice live {entropy := .error 1} three,twice live one {entropy := .error 1},
   twice live one three,twice live {one with resource := {canCopy := false}} three]

def mask (n : Nat) : Filter :=
  ⟨n.testBit 2,n.testBit 1,n.testBit 0⟩

def route (i : Invocation) : Port → Route
  | .clock => (timePlan i.grants i.wall).1
  | .discarded => i.discard.route
  | .finalDraw => i.finalDraw.route

def checkPort (b : Package) (i : Invocation) (p : Port) (ix : Nat) : IO Unit := do
  let vs := path i p
  let mut cuts := []
  for n in List.range (vs.length + 1) do
    let x := report i enabled p (vs.take n)
    let done := n == vs.length
    let visible := done && (p != Port.discarded)
    let other := if x.reply.isSome then none else some (0 : Int)
    unless inspect b i enabled x && x.reply.isSome == done &&
        (compare b i allow enabled x).isSome == visible &&
        (compare b i {} enabled x).isNone &&
        !(inspect b i enabled {x with reply := other}) &&
        !(inspect b i enabled {x with signals := x.signals ++ [("time_now",.entry true)]}) &&
        !(inspect b i enabled {x with draws := .enter false :: x.draws}) &&
        !(inspect b i enabled {x with time := .enter false :: x.time}) &&
        !(inspect b i enabled {x with prior := ⟨(9,99),.returned⟩ :: x.prior}) &&
        !(inspect b i enabled {x with seen := x.seen ++ [⟨(9,99),.returned⟩]}) do
      throw (IO.userError s!"cut {ix} {n}")
    cuts := [x.time.length+x.draws.length,x.signals.length] :: cuts
  let mut filters := []
  for k in List.range 8 do
    let h := mask k
    let y := report i h p vs
    unless inspect b i h y do throw (IO.userError "filter")
    filters := (y.signals.map (signalJson ·.2)) :: filters
  let z := report i enabled p vs
  log [toJson ix,toJson (routes.findIdx (· == route i p)),toJson z.prior.length,
    toJson z.reply,toJson cuts.reverse,toJson filters.reverse]

def controls (b : Package) : IO Unit := do
  unless linked b do throw (IO.userError "wrong package")
  Samples.cases b
  for r in routes do
    let vs := visits r
    unless walk b.program r vs.length == some vs &&
        (walk b.program r (vs.length-1)).isNone && tags vs == sequence r && compliant r do
      throw (IO.userError "wrong sequence")
    log [toJson (routes.findIdx (· == r)),toJson (vs.map Visit.pc)]
  for (i,ix) in packets.zipIdx do
    unless i.prepared && i.run b == some i.expected do throw (IO.userError s!"guest {ix}")
    for p in [Port.clock,.discarded,.finalDraw] do
      if applies i.tool p then checkPort b i p ix
      else if inspect b i enabled (report i enabled p []) then throw (IO.userError "wrong method")
  let mut edits := 0
  for (fn,k) in b.program.zipIdx do
    for ((op,e),pc) in fn.zipIdx do
      for cell in [(if op = .pass then Tag.fill else Tag.pass,e),
          (op,if e = .impossible then Edge.ret else Edge.impossible)] do
        if linked {b with program := b.program.set k (fn.set pc cell)} then
          throw (IO.userError "graph change")
        edits := edits + 1
  if linked {b with parent := {b.parent with program := []}} then throw (IO.userError "parent")
  let i := Invocation.mk .next (settings 1) (input 3) 3 none {} {}
  for bad in [{i with length := 2},{i with grants := settings 5},{i with grants := settings 6},
      {i with initial := {i.initial with exports := false}},
      {i with initial := {i.initial with memory := i.initial.memory.tail}},
      {i with lastCall := {resource := {budget := 1073741825}}},
      {i with lastCall := {resource := {budget := 65000}}},
      {i with firstCall := {resource := {budget := 65536}}}] do
    if inspect b bad enabled (report bad enabled .discarded []) then throw (IO.userError "preparation")
  let x := report i enabled .finalDraw i.finalDraw.path
  for q in [{allow with timing := .pending},{allow with authority := .forbid},
      {allow with sizes := .pending},{allow with residual := .forbid},{allow with tracing := .pending}] do
    if (compare b i q enabled x).isSome then throw (IO.userError "policy")
  log [toJson edits,toJson 1,toJson 8,toJson 5]

end SourceShim.Controls
