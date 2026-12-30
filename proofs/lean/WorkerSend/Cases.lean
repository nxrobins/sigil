import WorkerSend.Claim
import WorkerRead.Cases

namespace WorkerSend
open Functional.Wasm hiding Bytes Request header invoke
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue WorkerStream WorkerProcess

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
open WorkerStartup

/-- These are controlled application outcomes. Intermediate buffers
    and the exact segmentation of the underlying syscall are unknown.
    The partial and full controls explicitly flush their frontiers. -/
def script (mode size : Nat) : List Event :=
  match mode with
  | 0 => [.write size,.flush true]
  | 1 => [.fault]
  | 2 => [.write 2,.fault]
  | 3 => [.write size,.flush false]
  | 4 => []
  | 5 => [.write 2]
  | 6 => [.write size]
  | _ => [.interrupted,.write 2,.write (size - 2),.flush true]

def modes : List (String × Nat × Nat) := Id.run do
  let mut variants := [("normal",2,0)]
  for (label,arm) in [("install",0),("call",1)] do
    for kind in ["zero","prefix","flushed","late_zero","late_prefix","late_flushed","split"],
        i in [1:8] do
      variants := variants ++ [(label ++ "_" ++ kind,arm,i)]
  return variants

def argsFor (cut : Nat) : List (String × Array UInt8) :=
  [("call",#[255,0,13,255])] ++ if cut == 0 || cut == 7 then
    [("two",#[0,0]), ("max",Array.replicate 4096 97), ("lf",#[255,10,0]), ("empty",#[])]
  else []

def nameOf (x : Outcome) : String :=
  match x with
  | .failed => "worker"
  | .deadline => "deadline"
  | .received _ => "ok"

def decodeEvent (mode : Nat) (wire : Bytes) (log : String) : Option (String × Outcome) := do
  let w := send wire (script mode wire.length)
  let r ← WorkerRead.parse log w.accepted
  let m := WorkerRead.diagnostic r
  let c := m.counts
  guard (c.total = r.reads.length ∧ r.snapshot.buf = w.accepted)
  let pending := w.phase == .sending
  let kind := if pending then ExitKind.killed else .main
  let f : Flight := if pending then
      {primary := {query := ⟨0,some false⟩,group := .signalled}}
    else {primary := {group := .signalled}}
  let x := parent .darwin f kind w r
  let stop := if pending then "timeout" else "eof"
  guard (m.stop = if pending then WorkerRead.Stop.timeout else .eof)
  if pending then guard (x.queries = [] ∧ x.clock = false)
  if mode == 7 then
    guard (2 ∈ (r.reads.scanl (fun n a => n + a.attempt.bytes.length) 0))
  return (s!"{m.size} {c.chunks} {c.interrupts} {c.sleeps} {stop}", x.outcome)

def next (h : IO.FS.Handle) (label : String) : IO String := do
  let row ← h.getLine
  unless row.startsWith (label ++ " ") && row.endsWith "\n" do
    throw (IO.userError s!"wrong send row {label}")
  return ((row.dropEnd 1).drop (label.length + 1)).toString

def checkSend (h : IO.FS.Handle) (label : String) (cut : Nat) (wire : Bytes) : IO Outcome := do
  let some (counts,out) := decodeEvent cut wire (← next h label)
    | throw (IO.userError s!"read trace {label}")
  IO.println s!"{label} {counts}"
  IO.println s!"{label} {nameOf out}"
  return out

def absent (h : IO.FS.Handle) (label code : String) : IO Unit := do
  unless (← next h label) == "-" do throw (IO.userError s!"unexpected read {label}")
  IO.println s!"{label} 0 0 0 0 none"
  IO.println s!"{label} {code}"

def acceptedCall (d : Endpoint) (c : Call) (tag : Digest) (x : Outcome) : Bool :=
  let exchange : Admission.Exchange Bytes := match x with
    | .failed => .failed []
    | .deadline => .deadline
    | .received bytes => .frame (some d.held) (decode tag bytes)
  let actual := (Admission.run d c [] {} exchange).decision
  let expected := match x with
    | .failed => Admission.Decision.refused .rejected
    | .deadline => .refused .assumptions
    | .received _ => .returned (expectedReply d.frozen c)
  actual == expected

def replayTrial (h : IO.FS.Handle) (label : String) (arm mode : Nat)
    (d : Endpoint) (records : List Digest) (record cp : Digest) : IO Unit := do
  let key := readBE (fixed 181).val
  let tag := fixed 13
  let invokePlan := fun testCase => plan (fixture d records cp key .forge testCase)
    key d (table d record cp) tag
  let wrong := invokePlan "bad_sig" (.received (prefixBytes tag))
  unless wrong.error == rejected && !wrong.published do throw (IO.userError "signature")
  absent h (label ++ " wrong") "approval"
  let x ← checkSend h (label ++ " install") (if arm == 0 then mode else 0) (prefixBytes tag)
  let opening := invokePlan "ok" x
  let intended := match x with
    | .received _ => none
    | .failed => rejected
    | .deadline => deadline
  unless opening.error == intended && opening.published == intended.isNone do
    throw (IO.userError s!"installation {label}")
  if opening.published then
    for (name,bs) in argsFor mode do
      let c : Call := ⟨.forge,none,bs,bs.size+1⟩
      let bs := reply tag (expectedReply d.frozen c)
      let r ← checkSend h (label ++ " " ++ name) (if arm == 1 then mode else 0) bs
      unless acceptedCall d c tag r do throw (IO.userError s!"call {label}")
    let status := rawStatus d ⟨.forge,none,#[],1⟩ "stale"
    absent h (label ++ " stale") status

def checkLog (subjects : List (String × Endpoint × Digest × Digest))
    (records : List Digest) : IO Unit := do
  let h ← IO.FS.Handle.mk "sender-events.log" .read
  for (name,arm,cut) in modes do
    for (key,d,record,cp) in subjects do
      replayTrial h (key ++ " " ++ name) arm cut d records record cp
  unless (← h.getLine).isEmpty do throw (IO.userError "trailing event")

end WorkerSend
