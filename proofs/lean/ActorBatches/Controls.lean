import ActorBatches.Witness

namespace ActorBatches.Controls
open ActorTransfer (readyHost notice Notice deferred)
open ActorCounter (modulus)
open Witness

def ensure (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

def tag : Notice → Nat
  | .tick false => 1
  | .done true => 2
  | .done false => 3
  | .restarted n => 3 + n
  | _ => 99

def status : Receipt → Nat × Nat × Nat
  | .submission _ (.accepted _) => (1,0,0)
  | .drained _ es (.ok n) => (2,es.length,n)
  | .drained _ es (.error .stale) => (3,es.length,0)
  | .drained _ es (.error .exhausted) => (4,es.length,0)
  | _ => (99,0,0)

def finish (xs : List Call) (s : Resident) (rs : List Receipt) : IO Unit := do
  let p := (List.range 4).map fun id => (stream xs id).map Ticket.data
  ensure (accepts subject p xs (recordOf p xs (read s,rs))) "session"

def paths : IO Unit := do
  let mut s := start readyHost
  let mut total := 0
  let mut rounds := 0
  let mut cs := []
  let mut rs := []
  for line in ← IO.FS.lines "plans.tsv" do
    let some [op,id,i,x,y] := (line.splitOn "\t").mapM String.toNat? | throw (IO.userError "command")
    if op = 0 then
      finish cs.reverse s rs.reverse
      s := start readyHost
      cs := []
      rs := []
      total := 10
      IO.println (toString [0,(read s).balance,s.size,total,(read s).restarts,0,0,(read s).count])
    else
      let a := if op = 1 then post id i x y else Call.service x
      ensure (op ≤ 2 && fits a) "wire"
      let some (t,r) := step s a | throw (IO.userError "stuck")
      ensure (turn (read s) a == (read t,r)) "transition"
      let (code,k,n) := status r
      let ns := (r.trace.filterMap notice).map tag
      total := total + ns.length
      IO.println (toString ([code,(read t).balance,t.size,total,(read t).restarts,k,n] ++
        ns ++ [(read t).count]))
      s := t
      cs := a::cs
      rs := r::rs
    rounds := rounds + 1
  ensure (rounds = 11072) "rows"
  finish cs.reverse s rs.reverse

def refusals : IO Unit := do
  let p := workload
  let xs := schedule
  let r := predicted p xs
  ensure (accepts subject p xs r) "example"
  for bad in [post 0 0 4 5 :: xs,submissions.reverse,post 0 1 0 5 :: xs,
      [post 0 0 4 4],[post 2 0 4 5],xs ++ [.service modulus],
      [post 0 modulus 4 5],[post modulus 0 4 5]] do
    ensure (!(accepts subject p bad (predicted p bad))) "schedule"
  for z in [Payload.mk modulus 0,Payload.mk 0 modulus] do
    let bad := [Call.post ⟨0,0,z⟩]
    ensure (!(accepts subject [[z]] bad (predicted [[z]] bad))) "width"
  let z := Payload.mk 3 1
  let a := Call.post ⟨0,0,z⟩
  let b := Call.post ⟨1,0,z⟩
  let q := [[z,z],[z]]
  ensure (accepts subject q [a,b] (predicted q [a,b]) &&
    !(accepts subject q [a,a] (predicted q [a,a]))) "identical payloads"
  let split := submissions ++ [.service 1,.service 7,.service 2]
  let y := predicted p split
  ensure (script y.receipts == script r.receipts && y.final == r.final && y.log == r.log &&
    !(accepts subject p xs {r with receipts := y.receipts})) "boundaries"
  let [u,v,w,t,zero,.drained 8 es _,last] := r.receipts | throw (IO.userError "witness")
  for forged in [Receipt.drained 8 es (.ok 4),.drained 8 es (.error .stale),
      .drained 8 es.dropLast (.error .exhausted),.drained 8 es.reverse (.error .exhausted),
      .drained 8 (es ++ last.trace) (.error .exhausted)] do
    ensure (!(accepts subject p xs {r with receipts := [u,v,w,t,zero,forged,last]})) "failure"
  for bad in [{r with calls := split},{r with workload := p ++ [[]]},
      {r with receipts := r.receipts.dropLast},{r with log := ⟨0,r.log.retained.reverse⟩},
      {r with final := {r.final with queue := [deferred]}},
      {r with final := {r.final with ledger := {r.final.ledger with held := true}}},
      {r with final := {r.final with restarts := 3}}] do
    ensure (!(accepts subject p xs bad)) "record"
  for other in [{subject with mode := .tool},{subject with outer := some []},
      {subject with inner := subject.inner.set 449 2},{subject with grant := 193},
      {subject with replaySafe := false}] do
    ensure (!(accepts other p xs r)) "descriptor"

/-- Two maximum drains, two refused posts, and one audit eviction. -/
def pressure : IO Unit := do
  let n := 65536
  let p := [List.replicate n (Payload.mk 4 0),List.replicate (n+1) (Payload.mk 4 0)]
  let round := fun i => ((assigned p i).map Call.post) ++ [.service (modulus-1)]
  let xs := round 0 ++ round 1
  let some r := replay p xs | throw (IO.userError "pressure")
  ensure (r.final.queue.isEmpty && r.final.count = 4 && r.final.balance = 4 &&
    r.final.restarts = 0 && r.log.lost = 100001 && r.log.retained.length = 162152 &&
    r.receipts.length = 131075) "eviction"
  for i in [n-1,2*n+1] do
    let some (.submission _ .full) := r.receipts[i]? | throw (IO.userError "backpressure")
    let some (.drained _ es (.ok 65536)) := r.receipts[i+1]? | throw (IO.userError "drain")
    ensure (es.length = n) "attempts"
  ensure (accepts subject p xs r) "full replay"
  let wrong := r.log.retained.set 162151 .ready
  ensure (!(exactRecord r {r with log := ⟨100001,wrong⟩}) &&
    !(exactRecord r {r with receipts := r.receipts.dropLast})) "late changes"

end ActorBatches.Controls
