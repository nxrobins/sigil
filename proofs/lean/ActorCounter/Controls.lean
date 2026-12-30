import ActorCounter.Witness

namespace ActorCounter.Controls

def status : Event → Nat
  | .accepted _ => 1
  | .unknown => 2
  | .full => 3
  | .idle => 4
  | .popped _ .badHandler => 5
  | .popped _ .badLength => 6
  | .popped _ (.guest .stale) => 7
  | .popped _ (.guest .exhausted) => 8
  | .popped _ (.guest (.value _)) => 9

def payload (flags n x y dst : Nat) : Msg :=
  ⟨if flags % 2 = 0 then none else some 9, dst,
    if flags / 2 % 2 = 0 then "Tick" else "other",
    if flags < 4 then 635662282 else 0, ((pack x y) ++ [0,0,0]).take n⟩

def row (tag total reply : Nat) (s : State) : IO Unit :=
  IO.println (toString [tag,s.balance,s.queue.length,total,s.count,reply])

def ensure (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

def paths : IO Unit := do
  let mut state := initial 0
  let mut total := 0
  let mut rounds := 0
  for line in ← IO.FS.lines "plans.tsv" do
    let some [op,dst,flags,n,x,y] := (line.splitOn "\t").mapM String.toNat?
      | throw (IO.userError "command")
    if op = 0 then
      ensure (dst ≤ 136) "test grant"
      state := initial dst
      total := 2
      row 0 total modulus state
    else
      ensure (op ≤ 2 && n ≤ 19 && flags ≤ 7) "fields"
      let a := if op = 1 then Command.enqueue (payload flags n x y dst) else .pump
      ensure (wire a) "width"
      let some (next,e) := host state a | throw (IO.userError "stuck")
      ensure ((next,e) == transition state a) "machine"
      state := next
      if (notice e).isSome then total := total + 1
      let ret := match e with
        | .popped _ (.guest (.value v)) => v
        | _ => modulus
      row (status e) total ret state
    rounds := rounds + 1
  ensure (rounds = 3934) "missing commands"

open Witness in
def refusals : IO Unit := do
  let s := Witness.installed
  let cs := exampleScript
  let r := outcome s cs
  let claim := fun t => check s cs t
  ensure (check s cs r && r == (report cs (run (initial 136) cs))) "fixture"
  ensure (concrete (initial 136) cs == some (r.after,r.events)) "simulation"
  for other in [{s with mode := .tool},{s with outer := some []},{s with handler := 0},
      {s with moduleName := ""},{s with entryName := "Other"},{s with exportName := "tool__tool_main"},
      {s with actorType := 0},{s with size := 0},{s with budget := 137},
      {s with image := image.dropLast},{s with image := image ++ [0]}] do
    ensure (!(check other cs (outcome other cs))) "subject"
  for i in [:image.length] do
    for j in [:8] do
      let altered := image.set i (image[i]! ^^^ (1 <<< j).toUInt8)
      ensure (!accepts {s with image := altered}) "bit edit"
  for wrong in [{r with inputs := cs.reverse},{r with inputs := cs.dropLast},
      {r with events := r.events.reverse},{r with events := r.events.dropLast},
      {r with events := r.events ++ [.popped (request 136 1) (.guest (.value 137))]},
      {r with log := ⟨0,[]⟩},{r with log := ⟨1,r.log.retained⟩},
      {r with after := {r.after with queue := [request 136 1]}},
      {r with after := {r.after with count := 1}},{r with after := {r.after with balance := 136}},
      {r with after := {r.after with auth := root 137}},
      {r with after := {r.after with auth := {r.after.auth with owner := 2}}},
      {r with after := {r.after with auth := {r.after.auth with restarts := 1}}}] do
    ensure (!claim wrong) "history"
  for m in [{request 0 0 with sender := some modulus},{request 0 0 with receiver := modulus},
      {request 0 0 with handler := 4294967296}] do
    let bad := [Command.enqueue m]
    ensure (!(check s bad (outcome s bad))) "envelope"
  let q := {initial 136 with queue := List.replicate capacity (request 0 0)}
  ensure ((offer q (request 0 1)).2 == .full) "backpressure"
  ensure ((offer q {request 0 1 with receiver := 0}).2 == .unknown) "precedence"
  let log := record ⟨0,List.replicate (limit*2) .load⟩ .spawned
  ensure (log.lost == limit+1 && log.retained.length == limit &&
    log.retained.getLast? == some .spawned) "retention"
  ensure (execute 0 1024 0 1024 == some ⟨1024,0,.exhausted⟩) "long loop"
  ensure (execute (modulus-1) 1 (modulus-1) 2 == some ⟨0,0,.value 0⟩) "wrap"

end ActorCounter.Controls
