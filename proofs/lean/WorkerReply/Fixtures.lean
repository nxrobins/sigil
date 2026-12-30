import WorkerReply.Audit

namespace WorkerReply
open Functional.Wasm hiding Bytes Request
open Functional.Wasm.Admission Functional.Wasm.Review

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

open Deployment

private def load (name : String) : IO Bytes := do
  return (← IO.FS.readBinFile name).data.toList

private def digest (bytes : Bytes) : IO Digest := do
  if h : bytes.length = 32 then return ⟨bytes,h⟩
  else throw (IO.userError "expected 32 bytes")

/-- Local research fixtures only. The host independently constructs
    request bytes, digests, expected responses and result costs. -/
def checkFixture (key : String) (contract : Catalogue.Contract) (r : Binding.Record)
    (record : Bytes) : IO Unit := do
  let cp ← load (key ++ ".fcp")
  let cert ← load (key ++ ".v9")
  let frozen : Frozen := ⟨⟨contract,1,4096,2^64-1⟩,r.name,r.text,cp.drop 29⟩
  let d : Publication Bytes := ⟨frozen,record,r.sections,9,cert⟩
  unless frozen.original.companion == cp do throw (IO.userError "incorrect companion")
  for n in [:6] do
    let base := key ++ "-" ++ toString n
    let xs ← load (base ++ ".input")
    let call : Call := ⟨.forge,none,xs.toArray,2^64-1⟩
    let actual ← load (base ++ ".request")
    let wire ← load (base ++ ".response")
    let nonce ← digest (← load (base ++ ".nonce"))
    let expectedTag ← digest (← load (base ++ ".digest"))
    let mismatch ← digest (← load (base ++ ".different"))
    let link : Link Bytes := ⟨fun b => if b == actual then expectedTag else mismatch,id,nonce⟩
    let reads : Reads :=
      ⟨[⟨5,wire.take 13⟩,⟨6,[]⟩,⟨7,wire.drop 13⟩],8,true,⟨[9],some (true,9999999999)⟩⟩
    let worker : Observation Bytes := ⟨link,.sent reads,some d.held⟩
    let expected := expectedReply d.frozen call
    unless sent d call worker == actual && reply expectedTag expected == wire &&
        expectedTag.val != mismatch.val do throw (IO.userError "frame mismatch")
    let check (o : Observation Bytes) (want : Trace)
        (env : Conditions := {}) (time : Nat := 9999999999) := do
      unless decide (decideCall d call [] (timed env time) o = want) do
        throw (IO.userError s!"boundary mismatch {base}")
    let send (bs : Bytes) := {worker with events := .sent {reads with parts := [⟨0,bs⟩]}}
    let bad : Trace := ⟨.decode,.refused .rejected⟩
    check worker ⟨.complete,.returned expected⟩
    check {worker with link := {link with hash := fun _ => mismatch}} bad
    check (send (wire.take 40)) bad
    check (send (wire.take (wire.length-1))) bad
    check (send (wire ++ [0])) (if wire.length = 4148 then
      ⟨.transport,.refused .rejected⟩ else bad)
    check (send (reply expectedTag {expected with charge := expected.charge+1}))
      ⟨.comparison,.refused .rejected⟩
    check (send (reply expectedTag {expected with bytes :=
      if expected.bytes.isEmpty then #[255] else #[]})) ⟨.comparison,.refused .rejected⟩
    check {worker with fresh := none} ⟨.transport,.refused .rejected⟩
    check {worker with fresh := some {d.held with version := 8}} ⟨.transport,.refused .rejected⟩
    check {worker with events := .sent {reads with eof := false}} ⟨.transport,.refused .rejected⟩
    check {worker with events := .sent {reads with child := ⟨[],some (false,10000000000)⟩}}
      ⟨.transport,.refused .rejected⟩
    check {worker with events := .sent {reads with child := ⟨[],some (true,10000000000)⟩}}
      ⟨.transport,.refused .assumptions⟩
    check worker ⟨.clock,.refused .assumptions⟩ {} 10000000000
    check worker ⟨.decode,.refused .assumptions⟩ {finalLease := false}
    check (send []) ⟨.signedAgain,.refused .rejected⟩ {signatureAgain := false}
    check (send []) ⟨.recheck,.refused .unproved⟩ {recheck := some .unproved}
    check worker ⟨.signature,.refused .rejected⟩ {signature := false}
    check worker ⟨.capacity,.refused .assumptions⟩ {permit := false}
    check worker ⟨.lease,.refused .assumptions⟩ {initialLease := false}
    check worker ⟨.nonce,.refused .rejected⟩ {nonce := false}
    IO.println s!"Worker {base} request {actual.length} reply {wire.length} matched"
end WorkerReply
