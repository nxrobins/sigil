import HostEffects.Examples

namespace HostEffects.Controls
open StreamLine StreamLine.Examples

private def words : Nat → List Bytes
  | 0 => [[]]
  | n+1 => ([0,10,13,44,255] : Bytes).flatMap fun x => (words n).map (x :: ·)

private def pack (xs : Bytes) := xs.length :: xs.map UInt8.toNat
private def flags (bs : List Bool) := bs.map Bool.toNat

open CsvRead.Sample in
private def file (b : Bundle) (xs : Bytes) : Option Bytes := do
  let src := {source with fetch := fun _ => .complete obj xs}
  let .ran _ _ (.ok ys) ← CsvRead.replay b.csv request src memory (xs.length + 1) | none
  return ys

private def written (b : Bundle) (xs : Bytes) (authorized : Bool) (ts : List FileWrite.Turn) :
    Option (List Nat) := do
  let d := Examples.sink
  let roots := if authorized then d.writeRoots else []
  let out ← FileWrite.invoke b.write (d.input xs) d.readRoots roots d.world ts
  let contents ← FileWrite.observed d.files out.journal FileWrite.Sample.target
  return (decide (out.value < 0)).toNat :: out.value.natAbs :: pack contents

private def sample (b : Bundle) (xs csv : Bytes) (q : Nat)
    (l : Functional.Pilot.Layout) (engine : Engine) : Option (List Nat) := do
  let es ← emit (b.line l) engine policy (fun _ => ⟨q,q%2,q/2⟩) (2*xs.length+4) xs
  let line := (view es).written
  let run := accepts b l engine
  let report := run policy xs es
  let outputs := pack xs ++ [q] ++ pack csv ++ pack line ++ pack (view es).received
  if l != .normal || engine != .air then return outputs ++ flags [report line]
  return outputs ++ flags [
      report line, report (line ++ [10]), report line.dropLast, report csv,
      run policy (xs ++ [66]) es line, run policy (65::xs) es line,
      run policy xs es.dropLast line, run {policy with writeGrant := none} xs es line,
      run {policy with readGrant := none} xs es line]

private def row (xs : List Nat) : IO Unit :=
  IO.println ("[" ++ String.intercalate "," (xs.map toString) ++ "]")

private def mutations (b : Bundle) : List Bundle :=
  [ {b with declarations := []}, {b with declarations := installed},
    {b with declarations := profiles ++ [0]}, {b with line := fun _ => b.line .early},
    {b with line := fun _ => b.line .normal}, {b with csv := {b.csv with second := []}},
    {b with write := {b.write with contract := []}},
    {b with store := {b.store with reader := b.store.writer}},
    {b with sources := {b.sources with single := b.sources.double}},
    {b with http := {b.http with hdrs := b.http.secret}} ] ++
    [0,693,974,1269,1749,2118].map fun i => {b with declarations := profiles.set i 0}

def observations (b : Bundle) : IO Unit := do
  for candidate in b :: mutations b do
    row (flags [check candidate, (lookup candidate "ffi" "fs_read" 2).isSome,
      verify candidate .normal .air policy [13,10,255] full [13,10]])
  for x in inventory do
    row (flags [(lookup b "ffi" x.name x.arity).isSome,
      (lookup b "ffi" x.name (x.arity+1)).isSome, (lookup b "env" x.name x.arity).isSome])
  for xs in (List.range 4).flatMap words do
    let some csv := file b xs | throw (IO.userError "file read failed")
    let line := through xs
    let some good := written b csv true [.interrupted] | throw (IO.userError "write failed")
    let some short := written b line true [.quota 0,.failed] | throw (IO.userError "short write")
    let some denied := written b line false [] | throw (IO.userError "missing denial")
    row (pack xs ++ pack csv ++ good ++ short ++ denied)
    for q in [0,1,3] do
      for l in [Functional.Pilot.Layout.normal,.early] do
        for engine in [Engine.air,.wasm] do
          row ((sample b xs csv q l engine).getD [])

end HostEffects.Controls
