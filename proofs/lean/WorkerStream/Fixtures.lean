import WorkerStream.Audit

namespace WorkerStream
open Functional.Wasm hiding Bytes Request header
open Functional.Wasm.Admission Functional.Wasm.Review
open WorkerReply WorkerRequest Deployment Catalogue

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

private def inputBytes (path : String) : IO Bytes := do
  return (← IO.FS.readBinFile path).data.toList

private def digest (xs : Bytes) : IO Digest := do
  if h : xs.length = 32 then return ⟨xs,h⟩
  else throw (IO.userError "stream digest")

private def boundedAnswer (a : Reply) : IO ToolAnswer := do
  if h : a.charge < 256^8 ∧ a.bytes.size ≤ 4096 then return ⟨a,h⟩
  else throw (IO.userError "stream answer")

/-- A short staged image with controlled metadata and digest observations.
    These are model inputs, not executable code or operator approval. -/
private def staged : Image :=
  ⟨0,true,true,320,5,[⟨1,[0,255]⟩,⟨2,[3,4,5]⟩],3,4,true⟩

private def setup : Setup :=
  ⟨true,1,some ["0","1","2","3"],fun r =>
    let n := match r with
      | .core | .file => 0
      | .cpu => 8
      | .descriptors => 64
      | .address => 17179869184
    ⟨⟨none,none⟩,some ⟨some n,some n⟩⟩⟩

private def pieces (n t : Nat) : Schedule :=
  ⟨[.retryWrite t,.write 7 (t+1),.read 1 (t+2),.write 2 (t+3),.retryRead (t+4),
    .read 8 (t+5),.write (n-9) (t+6),.read 1 (t+7),.closeWrite,.read (n-10) (t+8)],
    t+9,true⟩

private def stream (p : Program) (u : Run) (xs : Bytes) : Outcome :=
  transport xs (exchange p u xs)

private def faults (u : Run) : List (Run × Outcome) :=
  let q := u.request
  let r := u.response
  let i := u.image
  let t := u.exit
  [({u with image := {i with regular := false}},.failed),
   ({u with image := {i with mode := 384}},.failed),
   ({u with image := {i with size := 6}},.failed),
   ({u with image := {i with chunks := [⟨0,[0,255,3,4,6]⟩]}},.failed),
   ({u with image := {i with eofTime := wall}},.deadline),
   ({u with image := {i with launchTime := wall}},.deadline),
   ({u with image := {i with spawned := false}},.failed),
   ({u with setup := {setup with armed := false}},.failed),
   ({u with setup := {setup with argc := 2}},.failed),
   ({u with setup := {setup with descriptors := some ["0","1","2","3","4"]}},.failed),
   ({u with setup := {setup with change := fun _ => ⟨⟨none,none⟩,none⟩}},.failed),
   ({u with request := {q with actions := [.retryWrite wall]}},.deadline),
   ({u with request := {q with actions := [.write 0 0]}},.failed),
   ({u with request := {q with actions := [.write 7 0,.closeWrite]}},.failed),
   ({u with request := {q with eof := false}},.failed),
   ({u with response := {r with actions := [.write 3 0,.read 3 0,.fault]}},.failed),
   ({u with response := {r with actions := [.retryRead wall]}},.deadline),
   ({u with response := {r with eofTime := wall}},.deadline),
   ({u with response := {r with eof := false}},.failed),
   ({u with exit := {t with polls := [wall]}},.deadline),
   ({u with exit := {t with pollExit := false}},.failed),
   ({u with exit := {t with finishExit := false}},.failed),
   ({u with exit := {t with waited := false}},.failed),
   ({u with exit := {t with group := .other}},.failed),
   ({u with exit := {t with exitZero := false}},.failed),
   ({u with exit := {t with elapsed := wall}},.deadline)]

private def checkStreams (d : Endpoint) (p : Program) (op : Op) (c : Call) (z : Digest)
    (xs want : Bytes) : IO Unit := do
  unless xs == wire (packet d z op) do throw (IO.userError "stream request")
  let u : Run := ⟨staged,setup,pieces xs.length 5,pieces want.length 15,
    ⟨[25,26],true,true,.permission,true,true,27⟩⟩
  let simple := uninterrupted staged setup xs want
  let linux := {p with os := Platform.linux}
  let exact := Outcome.received want
  unless decide (stream p u xs = exact) && decide (stream p simple xs = exact) &&
      decide (stream linux simple xs = exact) do throw (IO.userError "stream reply")
  unless decide (stream linux u xs = .failed) do throw (IO.userError "group permission")
  let checks := faults u
  for (run,expected) in checks do
    unless decide (stream p run xs = expected) do throw (IO.userError "stream fault")
  match op with
  | .install =>
    unless want == prefixBytes (p.build.hash xs) && (decode (p.build.hash xs) want).isNone do
      throw (IO.userError "stream install")
  | .call _ _ =>
    let verify (p : Program) (run : Run) (e : Conditions) (trace : Trace) := do
      let s := session d c p z run
      unless decide (decideCall d c [] e (parent d s) = trace) &&
        decide (decideCall d c [] e (history d c s) = trace) do
        throw (IO.userError "stream decision")
    let a := expectedReply d.frozen c
    verify p u {} ⟨.complete,.returned a⟩
    verify p simple {} ⟨.complete,.returned a⟩
    verify p u {finalLease := false} ⟨.decode,.refused .assumptions⟩
    verify p u {signatureAgain := false} ⟨.signedAgain,.refused .rejected⟩
    let bad ← boundedAnswer {a with charge := a.charge + 1}
    let wrong := {p with invoke := fun _ _ _ _ => some bad}
    verify wrong u {} ⟨.comparison,.refused .rejected⟩
  unless checks.length == 26 do throw (IO.userError "stream control inventory")

/-- Evaluate real request and response fixtures with controlled setup,
    launcher, compilation and hash observations. No files are executed. -/
def checkService (key : String) (d : Endpoint) (r : Binding.Record) : IO Unit := do
  let cp ← inputBytes (key ++ ".fcp")
  let cert ← inputBytes (key ++ ".v9")
  unless cp == d.frozen.original.companion && cert == d.held.evidence do
    throw (IO.userError "stream binding")
  let record ← digest ((cp.drop 29).take 32)
  let compiler ← digest ((cp.drop 61).take 32)
  let runtime ← digest ((cp.drop 93).take 32)
  let proof ← digest ((cp.drop 125).take 32)
  let kernel ← digest (cp.drop 157)
  let pin ← digest [65,136,136,165,63,38,242,230,154,202,131,215,63,109,210,249,
    130,120,157,189,30,47,93,180,160,136,37,234,107,245,13,30]
  let different ← digest (List.replicate 32 0)
  for i in [:7] do
    let base := key ++ "-" ++ toString i
    let input ← inputBytes (base ++ ".input")
    let z ← digest (← inputBytes (base ++ ".nonce"))
    let xs ← inputBytes (base ++ ".request")
    let want ← inputBytes (base ++ ".response")
    let tag ← digest (← inputBytes (base ++ ".digest"))
    let other ← digest (← inputBytes (base ++ ".different"))
    unless (i != 6 || input.isEmpty) && tag.val != other.val do
      throw (IO.userError "stream observations")
    let hash := fun bs : Bytes =>
      if bs == d.held.record then record else if bs == xs then tag else other
    let build : Build := ⟨true,hash,compiler,runtime,proof,proof,kernel⟩
    let c : Call := ⟨.forge,none,input.toArray,2^64-1⟩
    let op := if i == 6 then Op.install else invocation c
    let ans ← boundedAnswer (expectedReply d.frozen c)
    let p : Program := ⟨.darwin,pin,fun bs => if bs == [0,255,3,4,5] then pin else different,
      build,fun name source =>
        if name == r.name && source == r.text then some (captured d r) else none,
      fun f bs budget grants =>
        if i != 6 && f.record.encode == d.held.record && bs == input &&
          budget == c.budget && grants.isEmpty then some ans else none⟩
    checkStreams d p op c z xs want
    IO.println s!"Stream {base} 3 complete schedules and 27 faults matched"
end WorkerStream
