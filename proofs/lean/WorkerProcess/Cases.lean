import WorkerProcess.Claim
import WorkerStartup.Cases

namespace WorkerProcess
open Functional.Wasm hiding Bytes Request header
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue WorkerStream

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

open WorkerStartup

/-- All 344 signed integration inputs in source order. -/
def inputs : List (Array UInt8) := Id.run do
  let mut xs : Array (Array UInt8) := #[#[]]
  for len in [1:5] do
    for bits in [0:4^len] do
      let mut arg : Array UInt8 := #[]
      for i in [0:len] do
        arg := arg.push (#[0,10,13,255][(bits / 4^i) % 4]?.getD 0)
      xs := xs.push arg
  return xs.toList ++ [Array.replicate 136 97,Array.replicate 4096 97,
    (Array.replicate 4095 255).push 10]

def wordMax := 18446744073709551615

def budgets (echo : Bool) (arg : Array UInt8) : List Nat :=
  let cost := (arg.toList.takeWhile (· != 10)).length + 1
  if echo then [0,wordMax] else [cost,cost - 1,wordMax]

/-- Project the controlled observations to the typed exit computation.
    The general proofs handle arbitrary progress, actual tags and bytes.
    This corpus tests the given classes and exact accepted results. -/
def observed (cut : String) (bs : Bytes) : Outcome :=
  let late := cut == "expired" || cut == "expired_install"
  let killed := cut == "pipe" || cut == "masked" || cut == "pipe_install" || cut == "timeout"
  let last : Attempted := if killed then
      {query := ⟨0,some false⟩, group := .signalled, waited := some false}
    else {group := .permission}
  let f : Flight := { elapsed := if late then wall else 0, primary := last }
  let start := if cut = "pipe" ∨ cut = "masked" ∨ cut = "pipe_install" then Outcome.failed
               else if cut = "timeout" then .deadline else .received bs
  (conclude .darwin f start).outcome

def permitted (cut : String) : Bool :=
  let before := if cut == "busy" then filled
                else if cut == "recovered" then filled ++ [.busy 4] ++ drainFour
                else []
  (schedule {} (before ++ [.acquire 5])).isSome

def dispatch (d : Endpoint) (c : Call) (cut : String) : Admission.Decision :=
  let tag := fixed 13
  let expected := expectedReply d.frozen c
  let status := observed cut (reply tag expected)
  let result : Admission.Exchange Bytes := match status with
    | .deadline => .deadline
    | .failed => .failed []
    | .received bs => .frame (some d.held) (decode tag bs)
  let e : Conditions := {
    reader := cut != "stale", initialLease := cut != "latched", permit := permitted cut,
    finalLease := cut != "masked", onTime := cut != "clock" }
  let grants := if cut == "grant" then [(0,[])] else []
  (Admission.run d c grants e result).decision

def activated (d : Endpoint) (records : List Digest) (record cp : Digest)
    (route : Route) (cut : String) : String :=
  let key := readBE (fixed 181).val
  let a := fixture d records cp key route "ok"
  let tag := fixed 13
  let out := plan a key d (table d record cp) tag (observed cut (prefixBytes tag))
  match out.error with
  | none => if out.published && out.reserved then "ok" else "inconsistent"
  | some f => WorkerLease.visible (.refused f.code)

def rawStatus (d : Endpoint) (c : Call) (cut : String) : String :=
  match dispatch d c cut with
  | .refused .rejected => if cut = "stale" then "retired" else "policy"
  | .returned a => if a = expectedReply d.frozen c then "ok" else "wrong"
  | _ => "unexpected"

def presentedCall (d : Endpoint) (route : Route) (cut : String) : Call :=
  let c := WorkerLease.sigilCall d route
  {c with supplied := if cut == "present" then some "different".toUTF8.data.toList else c.supplied,
          input := if cut == "oversize" then Array.replicate 4097 0 else c.input,
          budget := if cut == "fuel" then 4098 else c.budget}

def exercises (image route : String) : List String :=
  ["ok","present","fuel","grant","oversize","pipe","recover"] ++
    (if image = "echo" ∧ route = "forge" then
       ["busy","held0","held1","held2","held3","recovered","timeout","expired","clock","alive"]
     else []) ++ ["masked","latched","stale"]

def runCases (name : String) (d signedEndpoint : Endpoint) (records : List Digest)
    (record cp wide : Digest) : IO Unit := do
  let mut i := 0
  let start := activated signedEndpoint records record wide .forge "install"
  IO.println s!"Decision {name} signed install {start}"
  for arg in inputs do
    for n in budgets (name == "echo") arg do
      let ans := rawStatus signedEndpoint ⟨.forge,none,arg,n⟩ "normal"
      IO.println s!"Decision {name} signed {i} {ans}"
      i := i+1
  let last := rawStatus signedEndpoint ⟨.forge,none,#[],wordMax⟩ "stale"
  IO.println s!"Decision {name} signed stale {last}"
  for route in [Route.forge,.mcp,.serve 4097,.library] do
    let label := routeName route
    let openResult := activated d records record cp route "install"
    IO.println s!"Decision {name} {label} install {openResult}"
    for cut in exercises name label do
      let ans := WorkerLease.visible (dispatch d (presentedCall d route cut) cut)
      IO.println s!"Decision {name} {label} {cut} {ans}"
    for install in ["pipe_install"] ++
        (if name = "echo" ∧ label = "forge" then ["expired_install"] else []) do
      let result := activated d records record cp route install
      IO.println s!"Decision {name} {label} {install} {result}"

end WorkerProcess
