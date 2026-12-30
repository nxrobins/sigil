import WorkerRead.Claim
import WorkerProcess.Cases

namespace WorkerRead
open Functional.Wasm hiding Bytes Request header invoke
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue WorkerStream WorkerProcess

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

open WorkerStartup

/-- No wire bytes in the log. Slice a freshly modelled response at
    the measured chunk boundaries, using the process suite's test tag.
    Count the real retry classes and validate successive clock samples. -/
def parse (events : String) (wire : Bytes) : Option Record := do
  let tokens := events.splitOn ","
  guard (tokens.length ≤ 16384)
  let mut minTime := 0
  let mut rest := wire
  let mut rev := []
  for item in tokens, i in [1:tokens.length+1] do
    let [k,n] := item.splitOn "@" | none
    let t ← n.toNat?
    guard (n = toString t ∧ minTime ≤ t ∧ t < 10^12)
    if i = tokens.length then
      guard ((k = "T" ∧ wall ≤ t) ∨ (k = "E" ∧ t < wall))
      return ⟨rev.reverse,t,k == "E"⟩
    guard (t < wall)
    minTime := if k == "B" then t + 1000000 else t
    if k == "B" || k == "I" then
      rev := Read.mk t (if k == "B" then .blocked else .interrupted) :: rev
    else
      let count ← k.toNat?
      guard (k = toString count ∧ 0 < count ∧ count ≤ rest.length)
      let x::xs := rest.take count | none
      rev := Read.mk t (.data x xs) :: rev
      rest := rest.drop count
  none

/-- For controls also run the modeled parent conclusion on the actual
    read boundary. A complete frame with no timely EOF must time out. -/
def replayOne (label events : String) (source : Option Bytes)
    (held : Option Nat) : Option String := do
  let some wire := source | do
    guard (events = "-" ∧ held = none)
    return s!"{label} 0 0 0 0 none"
  let r ← parse events wire
  let m := diagnostic r
  let c := m.counts
  guard (c.total = r.reads.length)
  let mut stopName := "eof"
  if let some cut := held then
    guard (cut ≤ wire.length ∧ r.snapshot.buf = wire.take cut ∧ m.stop = .timeout)
    let f : Flight := {primary := {group := .permission}}
    match (conclude .darwin f (plain r.snapshot)).outcome with
    | .deadline => pure ()
    | _ => none
    stopName := "timeout"
  else
    guard (m.stop = .eof ∧ r.snapshot.buf = wire)
  return s!"{label} {m.size} {c.chunks} {c.interrupts} {c.sleeps} {stopName}"

def checkRow (h : IO.FS.Handle) (label : String) (source : Option Bytes)
    (held : Option Nat := none) : IO Unit := do
  let row ← h.getLine
  unless row.startsWith (label ++ " ") && row.endsWith "\n" do
    throw (IO.userError s!"wrong read row {label}")
  let events := ((row.dropEnd 1).drop (label.length + 1)).toString
  let some out := replayOne label events source held
    | throw (IO.userError s!"bad read {label}")
  IO.println out

def checkEndpoint (h : IO.FS.Handle) (name : String) (d wide : Endpoint) : IO Unit := do
  let tag := fixed 13
  let install := some (prefixBytes tag)
  checkRow h s!"{name} signed install" install
  if name = "line" then
    for (key,arg,budget,cut) in [
        ("before_read",#[0,0],3,some 0),("short_read",#[0,0],3,some 2),
        ("before_eof",#[255,0,13,255],5,some 56),("after_holds",#[255,0,13,255],5,none)] do
      let c : Call := ⟨.forge,none,arg,budget⟩
      let a := expectedReply wide.frozen c
      unless a.bytes == arg && a.charge == budget && rawStatus wide c "normal" == "ok" do
        throw (IO.userError "invalid control")
      checkRow h s!"line control {key}" (some (reply tag a)) cut
  let mut i := 0
  for arg in inputs do
    for n in budgets (name == "echo") arg do
      let c : Call := ⟨.forge,none,arg,n⟩
      let wire := if rawStatus wide c "normal" == "ok" then
          some (reply tag (expectedReply wide.frozen c)) else none
      checkRow h s!"{name} signed {i}" wire
      i := i + 1
  checkRow h s!"{name} signed stale" none
  for route in [Route.forge,.mcp,.serve 4097,.library] do
    let label := routeName route
    checkRow h s!"{name} {label} install" install
    for cut in exercises name label do
      let c := presentedCall d route cut
      let wire := if ["present","fuel","grant","oversize","pipe","busy","timeout",
                       "masked","latched","stale"].contains cut then none
                  else some (reply tag (expectedReply d.frozen c))
      checkRow h s!"{name} {label} {cut}" wire
    checkRow h s!"{name} {label} pipe_install" none
    if name = "echo" ∧ label = "forge" then
      checkRow h "echo forge expired_install" install

def checkLog (subjects : List (String × Endpoint × Endpoint)) : IO Unit := do
  let h ← IO.FS.Handle.mk "events.log" .read
  for (k,d,s) in subjects do
    checkEndpoint h k d s
  unless (← h.getLine).isEmpty do throw (IO.userError "unexpected trailing read")

end WorkerRead
