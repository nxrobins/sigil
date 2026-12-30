import CsvRead.Replay

namespace CsvRead.Controls
open Sample

def present (xs : Bytes) : World :=
  ⟨fun _ => some obj, fun _ => .complete obj xs, .written⟩

def observed (d : Reader) (xs : Bytes) (b : Nat) : Option (Outcome × Nat × Reads) := do
  let .ran _ o result ← invoke d request (present xs) memory b | none
  return (result,o.spent,o.reads.reverse)

theorem original : observed .csv payload 7 =
    some (.ok [97,44,98],7,remember 1027 payload) := by decide +kernel

theorem edited : observed .comma payload 7 =
    some (.ok [97],7,remember 1027 payload) := by decide +kernel

theorem insufficient : observed .csv payload 6 =
    some (.fuel,6,remember 1027 payload) := by decide +kernel

theorem wrong_path :
    replay (image .csv) request source (install empty 1024 [97,47,99]) 7 = none := by
  decide +kernel

theorem overgrant : replay (image .csv) { request with netIO := true } source memory 7 =
    some .refused := by decide +kernel

theorem no_grant : replay (image .csv) { request with roots := [] } source memory 7 =
    some .refused := by decide +kernel

theorem short_read : observed .csv [255,0,13,10,99] 6 =
    some (.ok [255,0],6,remember 1027 [255,0,13,10,99]) := by decide +kernel

theorem fresh_empty : observed .csv [] 1 = some (.ok [],1,[]) := by decide +kernel

theorem over_budget : replay (image .csv) request source memory 18446744073709551616 = none := by
  decide +kernel

def checkEdits (d : Reader) : IO Nat := do
  let original := image d
  let mut count := 0
  for first in [false,true] do
    let xs := if first then original.first else original.second
    for i in [:xs.length] do
      for n in [:8] do
        let changed := xs.set i (xs[i]! ^^^ (1 <<< n.toUInt8))
        let edit := if first then {original with first := changed}
                    else {original with second := changed}
        if identify edit != none || check edit then throw (IO.userError "stale image")
        count := count + 1
  return count

def run : IO Unit := do
  let count := (← checkEdits .csv) + (← checkEdits .comma)
  unless count == 12368 do throw (IO.userError "bit coverage")
  let mut runs := 0
  for xs in [[],[0],[10],[13],[44],[255],[10,0],[13,10],[65,13,66],[65,10,13],[34,10,34],
      payload, [255,0,13,99], [13,13,10,0,44]] do
    for d in [Reader.csv,Reader.comma] do
      for b in [:xs.length+3] do
        let out := if b > xs.length then Outcome.ok (before d xs) else .fuel
        unless observed d xs b == some (out, min b (xs.length+1), remember 1027 (xs.take b)) do
          throw (IO.userError "wrong output or debit")
        runs := runs + 1
  IO.println s!"{count} single-bit image changes rejected, {runs} guest observations matched"

end CsvRead.Controls
