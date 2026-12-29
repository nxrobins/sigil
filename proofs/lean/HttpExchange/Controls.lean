import HttpExchange.Probe

namespace HttpExchange.Controls
open HttpHost HttpWatch
open HttpHost.Controls (input tag policy resource)
open HttpWatch.Probe (admission timeoutEvents emit)
open Probe (parser peer grants fmt)

def events (j : Job) (mode : Nat) : List Action :=
  let start := Action.signal (beforeReturn (.attempt j.initial))
  let endCall := timeoutEvents.map Action.signal
  let bind := Action.bindTarget 0 j.initial
  match mode with
  | 0 => full j fmt 0 (timelyEvents j)
  | 1 => full j fmt 0 (HttpWatch.Probe.schedule j 6)
  | 2 => [start,bind,.transmit 0 [0],.receipt 0 [0]] ++ endCall ++ [.transmit 0 [0,255]]
  | 3 => []
  | 4 => [start] ++ endCall
  | 5 => [start,bind,.transmit 0 [0,0],.receipt 0 [0],.settle 0 .pending,
           .signal (beforeReturn .dropGuard),.signal (beforeReturn .dropSender),
           .signal (.caller .dropTx),.signal (.caller .disconnect),.signal (.caller .dropRx)]
  | _ => [start,.settle 0 .failed] ++ (timelyEvents j).tail.map Action.signal

def scenario (b : Bundle) (k : Kind) (status n flag mode : Nat) : Option (List Int) := do
  let bytes := input k flag
  let i : KeyValue.Input := ⟨bytes ++ [0,0,0],bytes.length,true⟩
  let c := call k i 0 (Int32.ofNat bytes.length)
  let p := parser
  let g := {(policy flag) with net := grants flag}
  let v := match mode with
    | 2 | 4 | 5 => peer status 0 20
    | 6 => peer status 0 10
    | _ => peer status n flag
  let r := resource 0
  let a := admission 0 (mode != 3)
  let abort := mode == 5
  let header : List Int := [tag k,↑status,↑n,↑flag,↑mode]
  let .pass q := prepare p g c | do
    guard ((certify b p g c v r a abort fmt [] [] []).isNone)
    return header ++ [-1]
  let j := subject p g v q abort
  let xs := events j mode
  let e ← resolve a j (xs.filterMap erase)
  let t ← scan j fmt {} xs
  let vs := HttpWatch.Listing.blocks e.mode
  let ws := Listing.path j t
  let test := certify b p g c v r a abort fmt
  let ans ← test xs vs ws
  guard (ans.2 = (serve p g c v (a.schedule ans.1) r).visible ∧
    HttpWatch.Controls.policyChecks ans)
  guard ((test xs vs.dropLast ws).isNone ∧ (test xs vs (ws ++ [105])).isNone)
  guard ((test (.receipt 0 [0] :: xs) vs ws).isNone)
  if mode ≠ 3 then
    guard ((test xs vs ws.dropLast).isNone)
    let inserted := [Action.signal (beforeReturn (.attempt q)),.bindTarget 0 {q with body := [1]}]
    guard ((test (inserted ++ xs.tail) vs ws).isNone)
  return header ++ [↑t.requests.length,↑t.closed.length,↑(t.bytes Flight.sent).length,
    ↑(t.bytes Flight.observed).length,↑ans.1,ans.2.code,↑ans.2.after.bump]

def refusals : Option Nat := do
  let q := Request.mk HttpHost.Controls.initial .post [255,0] (Probe.fields 2)
  let j : Job := ⟨parser,grants 0,peer 301 1 0,q,false⟩
  let a := admission 0
  let begin := Action.signal (beforeReturn (.attempt q))
  let bind := Action.bindTarget 0 q
  let bytes := fmt 0 q
  let y := j.peer 0 q
  let ending := Action.settle 0 y
  let tx := Action.transmit 0 bytes
  let rx := Action.receipt 0 bytes
  let good := [begin,bind,tx,rx,ending]
  let some (_,t) := execution a j fmt good | none
  let split := [begin,bind,.transmit 0 [0,0],.receipt 0 [0],
    .transmit 0 [255,255,0],.receipt 0 [0,255,255,0],ending]
  guard (execution a j fmt good = execution a j fmt split)
  guard (t.bytes Flight.sent = bytes ∧ t.bytes Flight.observed = bytes)
  let tests := [[bind],[tx],[rx],[ending],[begin,tx],[begin,rx],[begin,ending],
    [begin,bind,bind],[begin,.bindTarget 1 q],[begin,.bindTarget 0 {q with fields := []}],
    [begin,.bindTarget 0 {q with method := .get}],[begin,.bindTarget 0 {q with url := Probe.port}],
    [begin,bind,.transmit 0 []],[begin,bind,.transmit 0 [1]],[begin,bind,tx,tx],
    [begin,bind,.transmit 1 bytes],[begin,bind,rx],[begin,bind,tx,.receipt 0 []],
    [begin,bind,tx,.receipt 1 bytes],[begin,bind,tx,.receipt 0 [255]],
    [begin,bind,tx,rx,rx],[begin,bind,.settle 1 y],[begin,bind,.settle 0 .failed],
    [begin,bind,.settle 0 .pending],[begin,bind,.signal (beforeReturn (.post .hop))],
    good ++ [ending],good ++ [tx],good ++ [rx],good ++ [bind],good ++ [begin]]
  guard (tests.all fun xs => (execution a j fmt xs).isNone)
  let changed := {j with parser := {parser with parse := fun _ => some Probe.port}}
  guard ((execution a changed fmt good).isNone)
  guard ((execution a j (fun _ _ => []) good).isNone)
  return tests.length + 2

def controls (b : Bundle) : IO Unit := do
  Probe.controls
  for k in [Kind.get,.post,.hdrs,.secret] do
    for status in [301,307] do
      for n in [0,1,2,5,6] do
        for flag in [0,1,2,3,4,11,14] do
          for mode in List.range 7 do
            let some row := scenario b k status n flag mode
              | throw (IO.userError s!"scenario {tag k} {status} {n} {flag} {mode}")
            emit row
  let some count := refusals | throw (IO.userError "unexpected exchange")
  let mut edits := 0
  for row in b.fetch, pc in List.range b.fetch.length do
    for newRow in [row ++ [0],if row = [] then [1] else []] do
      if HttpExchange.linked {b with fetch := b.fetch.set pc newRow} then
        throw (IO.userError "graph edit")
      edits := edits + 1
  if HttpExchange.linked {b with parent := {b.parent with program := []}} then
    throw (IO.userError "parent edit")
  emit [↑count,↑edits,1]

end HttpExchange.Controls
