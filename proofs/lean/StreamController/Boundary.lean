import StreamController.Transcript
import StreamController.Controls

namespace StreamController.Boundary
open StreamLine StreamBudget

def emptyRead := Examples.boot ++ StreamLine.turn {} 1 (.read 7 4) []

theorem protocol_only : replay Examples.policy emptyRead = some (.ready 2 .closeIn) := by
  decide +kernel

theorem premature {r : Record} (h : r.report.log.events = emptyRead)
    (i e b) : ¬ ∃ cs o, certify i e Examples.policy b [65] cs o = true ∧ o.record = r := by
  rw [characterization,h]
  have bad : ¬ Faithful {rest:=[65]} emptyRead := by
    simp [emptyRead,Examples.boot,StreamLine.turn,Faithful,Physical,change]
  exact fun yes => bad yes.1

def inputs : Nat → List Bytes
  | 0 => [[]]
  | n+1 => [0,10,13,255].flatMap fun x => (inputs n).map (x :: ·)

def bounds : IO Unit := do
  let mut amount := 0
  for n in List.range 4 do
    for xs in inputs n do
      let m := (through xs).length
      let slots := if xs.contains 10 then 2*m+3 else 2*m+4
      let budget := if xs.contains 10 then 2*m-1 else 2*m+1
      unless Sharp.charge xs == budget && Sharp.slots xs .start == slots do
        throw (IO.userError "formula")
      for img in [Evidence.line,Evidence.advance] do
        for e in [Engine.air,Engine.wasm] do
          for (c,b) in [(slots,budget),(slots-1,budget),(slots,budget-1)] do
            let predicted := if c == slots && b == budget then some (through xs) else none
            unless service img e Tight.singleton b xs Simultaneous.service c == predicted do
              throw (IO.userError "threshold")
            amount := amount+1
  let p := Examples.policy
  let i := Evidence.line
  let a := turn {} 0 ++ turn {} 1 ++ turn {} 2 ++ turn {} 3
  let b := turn ⟨9,0,0⟩ 0 ++ turn {} 1 ++ turn {} 2 ++ turn {} 3
  let some o := drive i .wasm p 1 [] a | throw (IO.userError "empty")
  let v := Transcript.mk a o
  unless drive i .wasm p 1 [] b == some o &&
      verifyTranscript i .wasm p 1 [] a v &&
      readAnswer i .wasm p 1 [] a v == some [] do
    throw (IO.userError "saturation")
  for t in [{v with commands := b},{v with observed.memory.rest := [1]},
      {v with observed.memory.sink := [10]},{v with observed.record.subject.budget := 2},
      {v with observed.record.report.log.calls := []},{v with observed.unused := [.cancel]}] do
    if verifyTranscript i .wasm p 1 [] a t || (readAnswer i .wasm p 1 [] a t).isSome then
      throw (IO.userError "transcript")
  if verifyTranscript i .wasm p 1 [] b v || (readAnswer i .wasm p 1 [] b v).isSome then
    throw (IO.userError "commands")
  if (drive i .air p (2^64) [] a).isSome then throw (IO.userError "width")
  for l in [Functional.Pilot.Layout.normal,.early] do
    if (drive (Evidence.mutant l) .air p 1 [] a).isSome then throw (IO.userError "image")
  IO.println [amount,7,3]

end StreamController.Boundary
