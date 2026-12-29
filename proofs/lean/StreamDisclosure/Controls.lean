import StreamDisclosure.Wire
namespace StreamDisclosure.Controls
open StreamCursor StreamLine StreamBudget StreamController

/-- Compare the two independently identified Unix objects by their
    logical roles after local identity checks. No host object IDs are
    exported. The byte observations here are private test evidence. -/
def pair : Files.Binding := ⟨(0,3),(0,7)⟩

def physical : Option (Nat × Files.Use) → List Nat
  | none => []
  | some (k,.start ..) => [k,0,0,0,0]
  | some (k,.read _ off cap xs) => [k,1,off,cap] ++ StreamLine.Controls.bytes xs
  | some (k,.write _ off xs) => [k,2,off,0] ++ StreamLine.Controls.bytes xs
  | some (k,.close obj off) => [k,if obj = pair.input then 3 else 4,off,0,0]

def cases : IO Unit := do
  let mut rows := 0
  let mut states := 0
  let mut effects := 0
  let mut guests := 0
  let mut authorized := 0
  let mut good := 0
  let mut blocked := 0
  let mut malformed := 0
  let mut altered := 0
  let i := Evidence.line
  for line in ← IO.FS.lines "plans.tsv" do
    let some ws := Words.numbers line | throw (IO.userError "numbers")
    let some (p,_,_,_) := Words.parse ws | throw (IO.userError "fields")
    let some claim := capture i .wasm ws | throw (IO.userError "capture")
    let t := claim.trace
    let obs := Files.records pair {} t.events
    unless Files.check pair i .wasm ws obs do throw (IO.userError "journal")
    if Files.matchesFiles ⟨pair.input,pair.input⟩ t.events obs then
      throw (IO.userError "alias")
    for changed in [none::obs,obs++[some (0,.close pair.output 0)]] do
      if Files.matchesFiles pair t.events changed then throw (IO.userError "surplus")
      altered := altered+1
    if !obs.isEmpty then
      if Files.matchesFiles pair t.events obs.tail then throw (IO.userError "truncated")
      altered := altered+1
    let closed := fresh {} i .wasm ws
    let result := fresh compact i .wasm ws
    let detail := fresh detailed i .wasm ws
    unless closed.isNone && detail.isSome == decide (gate p) &&
        result.isSome == detail.isSome && (result.bind Report.detail).isNone &&
        result.bind Report.answer == detail.bind Report.answer &&
        result.bind Report.answer == output i .wasm ws claim do
      throw (IO.userError "decision")
    if detail.isSome then authorized := authorized+1
    if (result.bind Report.answer).isSome then good := good+1
    if t.pc.1 == .normal (.stop .ok) && !t.unused.isEmpty then blocked := blocked+1
    for bad in [ws++[1],ws++[3,0,1],ws.take 6++[1,256]] do
      if (fresh detailed i .wasm bad).isSome then throw (IO.userError "malformed")
      malformed := malformed+1
    IO.println [pack closed,pack result,pack detail,obs.flatMap physical]
    states := states+t.marks.length
    effects := effects+(obs.filterMap id).length
    guests := guests+t.calls.length
    rows := rows+1
  IO.println [rows,states,effects,guests,authorized,good,blocked,malformed,altered]

end StreamDisclosure.Controls
