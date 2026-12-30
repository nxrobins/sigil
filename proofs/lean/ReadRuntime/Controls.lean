import ReadRuntime.Cases

namespace ReadRuntime.Controls
open CsvRead CsvRead.Sample

def words : Nat → List Bytes
  | 0 => [[]]
  | n+1 => ([0,10,13,44,255] : Bytes).flatMap fun x => (words n).map (x :: ·)

def row (xs : List Int) : IO Unit := IO.println ("[" ++
  String.intercalate "," (xs.map toString) ++ "]")

def sample (xs : Bytes) : Host :=
  {Cases.basic with fetch := fun _ => .complete obj xs}

def result (r : Request) (h : Host) (m : Memory) (budget : Nat) : List Int :=
  match run r h m budget with
  | some (.ran _ obs (.ok ys)) => 0 :: obs.spent :: ys.map (fun x => Int.ofNat x.toNat)
  | some (.ran _ obs .fuel) => [801,obs.spent]
  | some (.ran _ obs (.hostError k)) => [-Int.ofNat k,obs.spent]
  | _ => []

def trace (r : Request) (h : Host) : IO Unit := do
  let mem := install empty 1024 r.input
  let some x := machine h r mem | throw (IO.userError "missing normal return")
  let j := x.exit.journal
  let post := (initial h r mem).apply j
  let short := machine h r mem (x.visited.length-1)
  let exactRun := machine h r mem x.visited.length
  let some y := exactRun | throw (IO.userError "failed at exact bound")
  unless short.isNone && y.visited == x.visited && y.exit.raw == x.exit.raw do
    throw (IO.userError "inexact block count")
  row ([x.exit.raw,post.pages,post.bump,(hooks j).length,(visible j).length] ++
      x.visited.map Int.ofNat)

def probes : IO Unit := do
  let h := Cases.basic
  trace {request with input := [255]} h
  trace {request with input := List.replicate (pathLimit+1) 97} {h with arena := ⟨2,true,true,true⟩}
  trace request {h with lookup := fun _ => none}
  trace {request with roots := [[[98]]]} h
  trace request {h with fetch := fun _ => .unopened}
  trace request {h with fetch := fun _ => .interrupted obj [97]}
  trace request Cases.switched
  trace request (sample (List.replicate (fileLimit+1) 0))
  for n in [0,6,64509,64510,130045] do
    let w := sample (List.replicate n 97)
    for g in [false,true] do
      for b in [false,true] do
        for c in [false,true] do
          trace request {w with arena := ⟨1,g,b,c⟩}

def observations (a : Artifact) : IO Unit := do
  unless ReadRuntime.check a do throw (IO.userError "unrecognized subject")
  for (pc,body) in a.raw do
    let edit := a.raw.map fun (k,t) => (k,if k == pc then body ++ " " else t)
    if ReadRuntime.check {a with raw := edit} ||
        ReadRuntime.check {a with raw := a.raw.filter (·.1 != pc)} then
      throw (IO.userError "changed block accepted")
  for i in [:a.boundary.length] do
    if ReadRuntime.check {a with boundary := a.boundary.set i []} then
      throw (IO.userError "missing helper accepted")
  for xs in (List.range 4).flatMap words do
    let n := xs.length
    for fuel in (if n == 0 then [0,1,2] else [0,n,n+1]) do
      row (result request (sample xs) Sample.memory fuel)
  probes

end ReadRuntime.Controls
