import WorkerLaunch.Claim

namespace WorkerLaunch
open Functional.Wasm hiding Bytes Request header invoke
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue WorkerStream WorkerProcess
open WorkerStartup

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-- Executable check on the three measured boundaries of each launch.
    The binding and route checker supplies stable IDs in sorted order. -/
def number (s : String) : Option Nat := do
  let k ← s.toNat?
  guard (s = toString k ∧ k < 10^12)
  return k

def place (a : Array (Option Mark)) (k : Nat) (e : Mark) :
    Option (Array (Option Mark)) := do
  guard (a[k]? = some none)
  return a.set! k (some e)

def decode (gate : Bool) (rows : List String) :
    Option (List Mark × Nat × Nat) := do
  guard (rows.length = 1711)
  let mut a : Array (Option Mark) := Array.replicate (3*rows.length) none
  let mut sleeps := 0
  let mut delayed := 0
  for row in rows, i in [:rows.length] do
    let [id,_,_,_,before,after,stamps,first,second,third] := row.splitOn " " | none
    guard (id = toString i)
    let lo ← number before
    let hi ← number after
    guard (lo ≤ hi ∧ lo < wall)
    if gate then
      let last :: tried :: tail ← (stamps.splitOn ",").reverse.mapM number | none
      guard (last ≤ hi ∧ check lo tail.reverse (.free tried last) = .acquired)
      sleeps := sleeps + tail.length
      if !tail.isEmpty then delayed := delayed + 1
    else guard (stamps = "-")
    let x ← number first
    let y ← number second
    let z ← number third
    guard (x < y ∧ y < z)
    a ← place a x (.entered i)
    a ← place a y (.closed i)
    a ← place a z (.outside i)
  let marks ← a.toList.mapM (fun x => x)
  return (marks,delayed,sleeps)

def summary (gate : Bool) (rows : List String) : Option String := do
  let (marks,delayed,sleeps) ← decode gate rows
  let mut active := 0
  let mut peak := 0
  let mut others := 0
  for step in marks do
    match step with
    | .entered _ =>
      if active > 0 then others := others+1
      active := active+1
      peak := max peak active
    | .closed _ =>
      guard (active > 0)
      active := active-1
    | .outside _ => pure ()
  guard (active = 0)
  if gate then
    guard (replay none marks = some none ∧ peak = 1 ∧ others = 0 ∧ delayed > 0)
  else
    guard (replay none marks = none ∧ peak > 1 ∧ others > 0)
  return s!"{rows.length} {peak} {others} {delayed} {sleeps}"

def compare : IO Unit := do
  for (key,gate) in [("reference",false),("gated",true)] do
    let input ← IO.FS.readFile (key ++ ".log")
    let some output := summary gate ((input.dropEnd 1).toString.splitOn "\n")
      | throw (IO.userError ("unable to replay " ++ key))
    unless input.endsWith "\n" do throw (IO.userError "missing newline")
    IO.println (key ++ " " ++ output)

end WorkerLaunch
