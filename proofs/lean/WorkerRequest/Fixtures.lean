import WorkerRequest.Audit

namespace WorkerRequest
open Functional.Wasm hiding Bytes Request header
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply Deployment Catalogue

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

private def loadBytes (name : String) : IO Bytes := do
  return (← IO.FS.readBinFile name).data.toList

private def asDigest (xs : Bytes) : IO Digest := do
  if h : xs.length = 32 then return ⟨xs,h⟩
  else throw (IO.userError "digest length")

private def asAnswer (a : Reply) : IO ToolAnswer := do
  if h : a.charge < 256^8 ∧ a.bytes.size ≤ 4096 then return ⟨a,h⟩
  else throw (IO.userError "invalid tool answer")

private def checkJob (key : String) (w : Worker) (d : Endpoint) (r : Binding.Record)
    (want : Bytes) (xs : Bytes) (op : Op) (random : Digest) : IO Unit := do
  let x := packet d random op
  let some decoded := parse xs | throw (IO.userError "decode")
  unless wire x == xs && wire decoded == xs && decoded.op == op do
    throw (IO.userError "request shape")
  let some done := handle w xs | throw (IO.userError "positive child")
  unless done.response == want && done.capture.record.encode == r.encode &&
      done.capture.stable == some d.held.evidence do throw (IO.userError "receipt")
  let reject (other : Worker) := do
    unless (handle other xs).isNone do throw (IO.userError s!"unexpected success {key}")
  let j := w.job
  let b := j.build
  let f := captured d r
  let replace (f' : Capture) := {w with job := {j with compile := fun _ _ => some f'}}
  let changed ← asDigest (b.proof.val.reverse)
  unless changed.val != b.proof.val do throw (IO.userError "ineffective pin control")
  reject {w with job := {j with restricted := false}}
  reject {w with job := {j with readComplete := false}}
  reject {w with job := {j with build := {b with supported := false}}}
  reject {w with job := {j with build := {b with pinned := changed}}}
  reject {w with job := {j with build := {b with compiler := changed}}}
  reject {w with job := {j with compile := fun _ _ => none}}
  reject (replace {f with stable := none})
  reject (replace {f with stable := some (0 :: d.held.evidence)})
  reject (replace {f with emitted := 0 :: f.emitted})
  reject (replace {f with binary := false})
  reject {w with flushed := false}
  -- Hold the record digest fixed to isolate exact replay from hashing.
  let collision := {b with hash := fun _ => b.hash x.record}
  let wrong := {f with record := {r with host := 0 :: r.host}}
  reject {w with job := {j with build := collision,compile := fun _ _ => some wrong}}
  unless (handle w (xs ++ [0])).isNone && (handle w (xs.take (xs.length-1))).isNone do
    throw (IO.userError "truncation or trailing byte accepted")
  match op with
  | .install =>
    unless (decode (b.hash xs) want).isNone do throw (IO.userError "install as call")
  | .call budget input =>
    reject {w with invoke := fun _ _ _ _ => none}
    let c : Call := ⟨.forge,none,input.toArray,budget⟩
    let checks (worker : Worker) (response : Bytes) (e : Conditions) (trace : Trace) := do
      let reads : Reads :=
        ⟨[⟨0,response.take 7⟩,⟨1,response.drop 7⟩],2,true,⟨[3],some (true,4)⟩⟩
      let s : Session := ⟨worker,random,.sent reads⟩
      unless decide (decideCall d c [] e (parent d s) = trace) &&
          decide (decideCall d c [] e (history d c s) = trace) do
        throw (IO.userError "parent and child disagreement")
    let a := expectedReply d.frozen c
    checks w want {} ⟨.complete,.returned a⟩
    checks w want {finalLease := false} ⟨.decode,.refused .assumptions⟩
    checks w want {signatureAgain := false} ⟨.signedAgain,.refused .rejected⟩
    let bad ← asAnswer {a with charge := a.charge + 1}
    let wrongWorker := {w with invoke := fun _ _ _ _ => some bad}
    let some answer := handle wrongWorker xs | throw (IO.userError "wrong reply did not reach parent")
    checks wrongWorker answer.response {} ⟨.comparison,.refused .rejected⟩

/-- Only run over the independently generated local paired fixtures.
    Compilation, digest and launcher results are controlled observations. -/
def checkChild (key : String) (d : Endpoint) (r : Binding.Record) : IO Unit := do
  let cp ← loadBytes (key ++ ".fcp")
  let cert ← loadBytes (key ++ ".v9")
  unless cp == d.frozen.original.companion && cert == d.held.evidence &&
      d.held.record == r.encode && replay r d.held.record do throw (IO.userError "fixture binding")
  let compiler ← asDigest ((cp.drop 61).take 32)
  let runtime ← asDigest ((cp.drop 93).take 32)
  let proof ← asDigest ((cp.drop 125).take 32)
  let kernel ← asDigest (cp.drop 157)
  let identity ← asDigest ((cp.drop 29).take 32)
  for i in [:13] do
    let bad := r.fields.modify i (fun bytes => 0 :: bytes)
    let candidate := (r.encode.take 9) ++ Binding.frames 1 bad
    if replay r candidate then throw (IO.userError "changed M1 section")
  for n in [:7] do
    let base := key ++ "-" ++ toString n
    let installOp := n == 6
    let input ← loadBytes (base ++ ".input")
    let random ← asDigest (← loadBytes (base ++ ".nonce"))
    let xs ← loadBytes (base ++ ".request")
    let want ← loadBytes (base ++ ".response")
    let digest ← asDigest (← loadBytes (base ++ ".digest"))
    let mismatch ← asDigest (← loadBytes (base ++ ".different"))
    unless (!installOp || input.isEmpty) && digest.val != mismatch.val do
      throw (IO.userError "invalid child fixture inputs")
    let hash := fun bs : Bytes =>
      if bs == d.held.record then identity else if bs == xs then digest else mismatch
    let build : Build := ⟨true,hash,compiler,runtime,proof,proof,kernel⟩
    let job : Job := ⟨build,true,true,fun name text =>
      if name == r.name && text == r.text then some (captured d r) else none⟩
    let op := if installOp then Op.install else Op.call (2^64-1) input
    let c : Call := ⟨.forge,none,input.toArray,2^64-1⟩
    let correct ← asAnswer (expectedReply d.frozen c)
    let worker : Worker := ⟨job,fun f bs budget grants =>
      if !installOp && f.record.encode == d.held.record && bs == input &&
          budget == c.budget && grants.isEmpty then some correct else none,true⟩
    checkJob base worker d r want xs op random
    IO.println s!"Child {base} request {xs.length} reply {want.length} matched"
end WorkerRequest
