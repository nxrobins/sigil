import ReadRuntime.Machine

namespace ReadRuntime
open CsvRead

inductive Route where
  | argument | lookup | denied | failed | large | output
  deriving Repr, DecidableEq

def Route.blocks : Route → List Nat
  | .denied => [0,1,2,4,6,7,8,9,11,12,13,15,17,18,19,20,74,73,63,64,65]
  | .output => [0,1,2,4,6,7,8,9,11,12,13,14,22,51,52,53,54,56,57,59,60,61,62,65]
  | .large => [0,1,2,4,6,7,8,9,11,12,13,14,22,51,52,53,54,56,57,58,74,63,64,65]
  | .failed => [0,1,2,4,6,7,8,9,11,12,13,14,22,51,52,53,55,81,74,63,64,65]
  | .lookup => [0,1,2,4,6,7,8,10,79,63,64,65]
  | .argument => [0,1,2,5,64,65]

def routes := [Route.argument,.lookup,.denied,.failed,.large,.output]

theorem enumerated : ∀ x : Route, x ∈ routes ∧ x.blocks.length ≤ 24 := by
  intro x; cases x <;> decide +kernel

def beginRead (r : Request) : Journal := [.exports,.model (.call r.input),.arguments]
def resolved (r : Request) (s : String) (o : Option Object) :=
  beginRead r ++ [.model (.canonicalize s),.model (.resolved o)]
def checked (r : Request) (s : String) (o : Object) (ok : Bool) :=
  resolved r s (some o) ++ [.grantSnapshot,.model (.check o.path ok)]
def sent (r : Request) (s : String) (o : Object) :=
  checked r s o true ++ [.model (.read o.path)]
def obtained (r : Request) (s : String) (o : Object) (t : Transfer) :=
  sent r s o ++ [.model (.received t)]

def transferRun (h : Host) (r : Request) (s : String) (o : Object) (t : Transfer) : Run :=
  let j := obtained r s o t
  match t with
  | .complete _ xs =>
    let measured := j ++ [.measure xs.length]
    if xs.length > fileLimit then
      ⟨Route.large.blocks,emit (measured ++ [.releaseBytes]) (.error .tooLarge)⟩
    else
      let a := allocate h.arena r.bump xs.length
      ⟨Route.output.blocks,emit (measured ++ a.changes r.bump xs ++ [.releaseBytes])
        (a.response r.bump xs)⟩
  | _ => ⟨Route.failed.blocks,emit j (.error .io)⟩

def admitted (h : Host) (r : Request) (s : String) (o : Object) : Run :=
  if r.allows o.path then transferRun h r s o (h.fetch o.path)
  else ⟨Route.denied.blocks,emit (checked r s o false ++
    [.diagnostic "fs_read" (-403) 0,.releasePath]) (.error .forbidden)⟩

def summary (h : Host) (r : Request) : Except Issue String → Run
  | .error e => ⟨Route.argument.blocks,emit (beginRead r) (.error e)⟩
  | .ok s => match h.lookup s with
    | none => ⟨Route.lookup.blocks,emit (resolved r s none) (.error .unresolved)⟩
    | some o => admitted h r s o

def path (h : Host) (r : Request) := summary h r (textOf r)

variable {h : Host} {r : Request} {m : Memory}

end ReadRuntime
