import WorkerStartup.Claim

namespace WorkerStartup
open Functional.Wasm hiding Bytes Request header
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue WorkerStream

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def experiments (subject route : String) : List String :=
  ["ok","renew","private","profile","unknown","route","stage","image","busy","floor","stale",
   "folder","missing","digest","utf8","bundle","version","length","lost","full","subject",
   "bad_sig","both","after_loss","bound"] ++
  (if route = "serve" then ["zero","large"] ++ (if subject = "echo" then [] else ["small"]) else []) ++
  (if subject = "echo" ∧ route = "forge" then ["early","clock","late"] else [])

def fixed (b : UInt8) : Digest := ⟨List.replicate 32 b,by simp⟩

/-- The table uses the real two material digests from the independent
    runner. The activation theorem quantifies over the actual hash function.
    Arbitrary transport schedules are exercised by the stream layer. -/
def table (d : Endpoint) (record companion : Digest) (xs : Bytes) : Digest :=
  if xs == d.frozen.original.companion then companion else
  if xs == d.held.record then record else fixed 0

def fixture (d : Endpoint) (records : List Digest) (companion : Digest) (key : Nat)
    (route : Route) (x : String) : Entry :=
  let last := if x = "renew" ∨ x = "stale" then 1 else 0
  let gen := generation d
  let bad := { WorkerLease.Readback.intact key gen with ledger := none }
  let installed := WorkerLease.Readback.intact key gen
  let prior := WorkerLease.Readback.intact key last
  let name := routeName route
  let called := match x with
    | "route" => if name == "forge" then Route.library else .forge
    | "zero" => .serve 0
    | "small" => .serve 4096
    | "large" => .serve 4098
    | _ => route
  let parsed := match x with
    | "private" => rejected
    | "profile" | "unknown" => unsupported
    | _ => none
  let op : Opening := {
    parsed, routeName := name, route := called, minimum := gen-1, previous := last
    privateStage := x != "stage", pinned := if x == "image" then rejected else none
    acquisition := if x == "busy" then full else none
    recovered := prior, unchanged := prior, committed := installed }
  let release : Release := {
    privateDir := x != "folder", companion := if x == "missing" then unproved else none
    source := if x == "utf8" then rejected else none
    bundle := if x == "bundle" then rejected else none
    observed := { version := if x == "version" then 8 else 9 }
    elapsed := if x == "early" then wall else 0
    bytes := if x == "length" then 63 else 64 }
  let dispatch : Dispatch := {
    before := if x == "lost" then bad else installed
    active := if x == "full" then 4 else 0
    subject := if x == "subject" then rejected else none
    auth := x != "bad_sig" && x != "both"
    after := if x == "after_loss" || x == "both" then bad else installed
    elapsed := if x == "clock" then wall else 0 }
  { op, release, dispatch
    companionPin := if x == "digest" then fixed 18 else companion
    boundRecords := if x == "bound" then [] else records
    elapsed := if x == "late" then wall else 0 }

def publicStatus : Fault → String
  | none => "ok -"
  | some f =>
    let code := match f.code with
      | .rejected => "rejected"
      | .unsupported => "unsupported"
      | .unproved => "unproved"
      | .assumptions => "assumptions_unmet"
    code ++ " " ++ f.detail

/-- Use a healthy response for the controlled dispatch, with a separate
    proof of the full exchange. The failure cases alter the observations
    at the Rust cut, never the verdict. -/
def replayCases (name : String) (one two : Endpoint) (records : List Digest)
    (record digestOne digestTwo : Digest) : IO Unit := do
  let key := readBE (fixed 181).val
  for route in [Route.forge,.mcp,.serve 4097,.library] do
    let label := routeName route
    for x in experiments name label do
      let next := x == "renew" || x == "floor"
      let d := if next then two else one
      let pin := if next then digestTwo else digestOne
      let entry := fixture d records pin key route x
      let tag := fixed 13
      let result := plan entry key d (table d record pin) tag (.received (prefixBytes tag))
      let high := if result.reserved then generation d else entry.op.previous
      unless result.published == result.events.contains "publish" &&
        result.error.isNone == result.events.contains "issue" do
        throw (IO.userError "inconsistent publication")
      IO.println s!"Start {name} {label} {x} {high} {publicStatus result.error} {String.intercalate "." result.events}"

end WorkerStartup
