import StreamCursor.Decision
namespace StreamCursor.Controls
open StreamLine StreamBudget StreamController

def mutations (z : Claim) : List Claim :=
  let s := z.trace
  [{z with subject.budget:=z.subject.budget+1},
   {z with subject.policy.input:=z.subject.policy.input+1},
   {z with plan:=z.plan ++ [5,0,0]},
   {z with trace.handles.rd:=s.handles.rd+1},
   {z with trace.handles.wr:=s.handles.wr+1},
   {z with trace.handles.output:=s.handles.output ++ [10]},
   {z with trace.pc.snd:=s.pc.2+1},
   {z with trace.marks:=s.marks.drop 1},
   {z with trace.events:=s.events ++ [.cancel]},
   {z with trace.calls:=s.calls ++ [⟨0,0,[],predict [] 0⟩]},
   {z with trace.unused:=s.unused ++ [.cancel]}]

def malformed (ws : List Nat) :=
  [ws ++ [0], ws ++ [0,0,1], ws ++ [5,1,0],ws ++ [2,0,2^64],
   ws.take 6 ++ [1,256],ws.take 5 ++ [2^64,0],ws.take 6 ++ [1],ws ++ [6,0,0]]

def cases : IO Unit := do
  let mut index := 0
  let mut samples := 0
  let mut guests := 0
  let mut changes := 0
  let mut clean := 0
  let mut good := 0
  let mut invalid := 0
  for line in ← IO.FS.lines "plans.tsv" do
    let some ws := Words.numbers line | throw (IO.userError "numbers")
    let some (p,b,xs,cs) := Words.parse ws | throw (IO.userError "fields")
    unless ws == Words.row p b xs cs do throw (IO.userError "round trip")
    let i := Evidence.line
    let some z := capture i .wasm ws | throw (IO.userError "capture")
    let zt := z.trace
    let some o := StreamController.drive i .wasm p b xs cs | throw (IO.userError "run")
    unless summary zt == project o && zt.handles.memory xs == o.memory &&
        row index xs zt == StreamController.Controls.row index o &&
        zt.marks.length == zt.events.length + 1 &&
        zt.marks.getLast? == some (mark zt.handles zt.pc) do throw (IO.userError "projection")
    for image in [i,Evidence.advance] do
      for engine in [Engine.air,Engine.wasm] do
        unless session image engine p b xs cs == zt do throw (IO.userError "layout")
    let verified := matchesRun (some z) z
    unless verified == zt.unused.isEmpty do throw (IO.userError "suffix")
    if verified then
      clean := clean+1
      for changed in mutations z do
        if changed == z || matchesRun (some z) changed then throw (IO.userError "edit")
        changes := changes+1
    let result := output i .wasm ws z
    let success := verified && zt.pc.1 == .normal (.stop .ok)
    unless result == (if success then some (through xs) else none) do
      throw (IO.userError "incorrect output")
    if success then good := good+1
    for bad in malformed ws do
      if (Words.parse bad).isSome then throw (IO.userError "malformed")
      invalid := invalid+1
    IO.println (instrumented index xs zt)
    samples := samples+zt.marks.length
    guests := guests+zt.calls.length
    index := index+1
  IO.println [index,samples,guests,clean,good,changes,invalid]

end StreamCursor.Controls
