import ActorTransfer.Witness

namespace ActorTransfer.Controls
open ActorCounter (modulus pack)

def status : Event → Nat
  | .accepted _ => 1
  | .full => 2
  | .idle => 3
  | .attempted _ _ (some _) => 4
  | .attempted _ ⟨_,_,.stale⟩ none => 6
  | .attempted _ ⟨_,_,.exhausted⟩ none => 7
  | .attempted _ ⟨_,_,.value _⟩ none => 8
  | .invalid => 9

def row (s : Service) (tag total raw output : Nat) : IO Unit :=
  IO.println (toString [tag,s.balance,s.queue.length,total,s.restarts,s.count,raw,output])

def ensure (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

def paths : IO Unit := do
  let mut s := install readyHost
  let mut total := 0
  let mut rounds := 0
  let mut cs : List Cmd := []
  for line in ← IO.FS.lines "plans.tsv" do
    let some [op,x,y] := (line.splitOn "\t").mapM String.toNat? | throw (IO.userError "command")
    if op = 0 then
      ensure (check Witness.installed cs.reverse (outcome cs.reverse)) "batch"
      let some origin := launch.map extract | throw (IO.userError "start")
      ensure (origin == readyHost) "startup"
      s := install origin
      cs := []
      total := 10
      row s 0 total modulus modulus
    else
      let a := if op = 1 then send x y else Cmd.pump
      ensure (op ≤ 2 && x < modulus && y < modulus && admitted a) "wire"
      cs := a::cs
      let some (t,e) := concrete s a | throw (IO.userError "stuck")
      ensure ((t,e) == next s a) "transition"
      s := t
      if (notice e).isSome then total := total + 1
      let raw := match e with
        | .attempted _ r _ => r.count
        | _ => modulus
      let ret := match e with
        | .attempted _ ⟨_,_,.value v⟩ _ => v
        | _ => modulus
      row s (status e) total raw ret
    rounds := rounds + 1
  ensure (rounds = 5856 && check Witness.installed cs.reverse (outcome cs.reverse)) "batch"

open Witness in
def refusals : IO Unit := do
  let cs := Witness.history
  let s := installed
  let r := outcome cs
  ensure (check s cs r && actual cs == some r) "example"
  for other in [{s with mode := .tool},{s with outer := some []},{s with startId := 0},
      {s with moduleName := ""},{s with entry := "Worker"},{s with mainId := workerId},
      {s with target := "Main"},{s with childId := 0},{s with handler := 635662282},
      {s with functions := s.functions.reverse},{s with sizes := [8,16]},
      {s with replaySafe := false},{s with grant := 193},
      {s with inner := image.dropLast},{s with inner := image ++ [0]}] do
    ensure (!(check other cs r)) "subject"
  for i in [:image.length] do
    for j in [:8] do
      let changed := image.set i (image[i]! ^^^ (1 <<< j).toUInt8)
      ensure (!accepts {s with inner := changed}) "bit mutation"
  let stale := {live with retained := some 0}
  for a in [Cmd.submit 1 3796193677 [],.submit 2 tickId [],.submit 2 0 (pack 0 0),
      .submit 3 tickId (pack 0 0),.submit 2 tickId (pack 0 0 ++ [0])] do
    let bad := cs ++ [a]
    ensure (!(check s bad (outcome bad))) "protocol"
  for o in [{r.origin with history := startup.reverse},{r.origin with fuel := 3},
      {r.origin with queue := []},{r.origin with stack := [4]},
      {r.origin with history := startup ++ [.moved 1 live]},
      {r.origin with history := startup ++ [.request 3 0 5]}] do
    ensure (!(check s cs {r with origin := o})) "nested"
  for f in [{r.final with ledger := stale},{r.final with ledger := {live with held := true}},
      {r.final with ledger := {live with parent := 192}},{r.final with restarts := 3},
      {r.final with count := 5},{r.final with balance := 5},{r.final with queue := [deferred]}] do
    ensure (!(check s cs {r with final := f})) "authority"
  for wrong in [{r with commands := cs.reverse},{r with events := r.events.reverse},
      {r with events := r.events.dropLast},{r with events := r.events ++ [.accepted deferred]},
      {r with log := ⟨0,[]⟩},{r with log := ⟨1,r.log.retained⟩}] do
    ensure (!(check s cs wrong)) "report"
  let full := {install readyHost with queue := List.replicate 65536 deferred}
  ensure ((next full (send 0 1)).2 == .full) "backpressure"
  let l := record ⟨0,List.replicate (limit*2) .load⟩ .ready
  ensure (l.lost == limit+1 && l.retained.length == limit) "retention"
  ensure (give live 1 == none && splitOff live 1 == none &&
    !mayWait .worker .main && !mayWait .main .main && !mayWait .worker .worker) "cycle"
  for op in [Instr.spawn,.ask,.send,.split,.alloc,.debit] do
    ensure ((replayInit 1 (initCode ++ [op])).isNone) "extra effect"
  ensure (tick (modulus-1) 1 (modulus-1) 2 == some ⟨0,0,.value 0⟩) "wrap"

end ActorTransfer.Controls
