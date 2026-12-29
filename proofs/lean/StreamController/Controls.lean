import StreamController.Total

namespace StreamController.Controls
open StreamLine StreamBudget

/-- Synthetic test data. A wire grant of zero means absent. -/
def grant (n : Nat) := if n = 0 then none else some n

def decode : List Nat → Option (List Pulse)
  | [] => some []
  | 0::n::0::tail => (decode tail).map (.issue n :: ·)
  | 1::n::0::tail => (decode tail).map (.delay n :: ·)
  | 2::n::k::tail => (decode tail).map (.transfer n k :: ·)
  | 3::n::0::tail => (decode tail).map (.reply n true :: ·)
  | 4::n::0::tail => (decode tail).map (.reply n false :: ·)
  | 5::0::0::tail => (decode tail).map (.cancel :: ·)
  | _ => none

def fields (line : String) : Option (Policy × Nat × Bytes × List Pulse) := do
  let ns ← (line.splitOn "\t").mapM String.toNat?
  guard (ns.all (· < 2^64))
  let i::o::r::w::cap::b::n::data := ns | none
  let raw := data.take n
  guard (raw.length = n ∧ raw.all (· < 256))
  return (⟨i,o,grant r,grant w,cap⟩,b,raw.map Nat.toUInt8,← decode (data.drop n))

def status : Result → List Nat
  | .normal (.stop .ok) => [0,0]
  | .exhausted => [1,0]
  | .normal (.stop .cancelled) => [2,0]
  | .normal (.stop (.failed n)) => [3,n]
  | .normal (.stop .denied) => [4,0]
  | .normal (.ready n _) => [5,n]
  | .normal (.pending n _ flag) => [if flag then 7 else 6,n]
  | .normal (.held n _ flag) => [if flag then 9 else 8,n]

def row (id : Nat) (o : Observation) : List Nat :=
  StreamBudget.Controls.row id o.record.report ++ status o.record.report.result ++
    [o.unused.length] ++ StreamLine.Controls.bytes o.memory.rest ++
      StreamLine.Controls.bytes o.memory.sink

def edits (i : Image) (p : Policy) (b : Nat) (xs : Bytes) (cs : List Pulse)
    (o : Observation) : IO Nat := do
  let m := o.memory
  let r := o.record.report
  let bad := [{o with memory.rest := 0::m.rest},{o with memory.sink := 10::m.sink},
    {o with record.subject.budget := b+1},{o with record.subject.engine := .air},
    {o with record.report.log.left := r.log.left+1},
    {o with record.report.log.events := r.log.events ++ [.cancel]},
    {o with unused := [.cancel]}]
  for z in bad do
    if certify i .wasm p b xs cs z then throw (IO.userError "changed witness")
  if certify i .wasm p b (xs ++ [0]) cs o then throw (IO.userError "changed source")
  if certify i .wasm {p with capacity := p.capacity+1} b xs cs o then
    throw (IO.userError "changed grant context")
  if certify i .wasm p b xs (cs ++ [.cancel]) o then throw (IO.userError "changed controls")
  return bad.length+3

def cases : IO Unit := do
  let mut index := 0
  let mut paidCalls := 0
  let mut changed := 0
  let mut extra := 0
  let mut success := 0
  for line in ← IO.FS.lines "plans.tsv" do
    let some (p,b,xs,cs) := fields line | throw (IO.userError "plan")
    let i := Evidence.line
    let some o := drive i .wasm p b xs cs | throw (IO.userError "drive")
    let r := o.record.report
    let es := r.log.events
    let v := view es
    unless v.received ++ o.memory.rest == xs && v.written == o.memory.sink &&
        cs.drop es.length == o.unused && check i .wasm p b es o.record do
      throw (IO.userError "effect mismatch")
    for j in [i,Evidence.advance] do
      for engine in [Engine.air,Engine.wasm] do
        let some same := drive j engine p b xs cs | throw (IO.userError "other layout")
        unless same == {o with record.subject := StreamBudget.bind j engine p b} do
          throw (IO.userError "engine mismatch")
    let clean := {o with unused := []}
    unless certify i .wasm p b xs (cs.take es.length) clean &&
        certify i .wasm p b xs (es.map (encode minimal)) clean do
      throw (IO.userError "command reconstruction")
    let accepted := o.unused.isEmpty && r.result == .normal (.stop .ok)
    unless answer i .wasm p b xs cs o == (if accepted then some (through xs) else none) do
      throw (IO.userError "answer")
    if accepted then success := success+1
    if !o.unused.isEmpty then extra := extra+1
    if xs.length ≤ 11 && (index%7 == 0 || !o.unused.isEmpty) then
      changed := changed + (← edits i p b xs (cs.take es.length) clean)
    paidCalls := paidCalls + r.log.calls.length
    IO.println (row index o)
    index := index+1
  IO.println [index,paidCalls,success,extra,changed]

end StreamController.Controls
