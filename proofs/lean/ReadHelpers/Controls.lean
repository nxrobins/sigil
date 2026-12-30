import ReadHelpers.Check

namespace ReadHelpers.Controls
open CsvRead ReadRuntime

def row (xs : List Int) : IO Unit :=
  IO.println ("[" ++ String.intercalate "," (xs.map toString) ++ "]")

def input (w : Nat) (p n : Int) : IO Unit := do
  let m : Memory := fun i => some (if i < 4 then UInt8.ofNat (w >>> (8*i)) else 0)
  let some o := Input.execute m 131072 pathLimit p n | throw (IO.userError "argument")
  let v ← match o.state with
    | .text s => do
      unless s.toUTF8.size == n.toNat &&
        s.toUTF8.data.toList.zipIdx.all (fun (x,i) => some x == m (p.toNat+i)) do
        throw (IO.userError "argument contents")
      pure (Int.ofNat s.toUTF8.size)
    | .error c => pure (-Int.ofNat c)
    | _ => throw (IO.userError "argument reply")
  unless (Input.execute m 131072 pathLimit p n (o.blocks.length-1)).isNone do
    throw (IO.userError "input threshold")
  let paths := [Input.negative (-1), Input.negative 0, Input.capped,
    Input.scanned false, Input.scanned true]
  row [0,v,o.blocks.length,paths.idxOf o.blocks]

def report (c : Output.Config) : IO Unit := do
  let some o := Output.execute c | throw (IO.userError "output")
  let (v,e) ← match o.state with
    | .packed e v => pure (v,e)
    | .reported e code => pure (-Int.ofNat code,e)
    | _ => throw (IO.userError "output reply")
  let pages := c.arena.pages + match e.growth with
    | some (n,true) => n
    | _ => 0
  let ptr := match e.update with
    | some (p,true) => p
    | _ => c.bump
  unless (Output.execute c (o.blocks.length-1)).isNone do throw (IO.userError "output threshold")
  row [1,v,pages,ptr,o.blocks.length,Output.routes.idxOf o.blocks]

def controls (s : Subject) : IO Unit := do
  unless accepts s do throw (IO.userError "subject")
  for (f,body) in s.input.zipIdx.map Prod.swap do
    for i in [:body.length] do
      if accepts {s with input := s.input.set f (body.eraseIdx i)} then
        throw (IO.userError "missing input block")
  for (f,body) in s.output.zipIdx.map Prod.swap do
    for i in [:body.length] do
      if accepts {s with output := s.output.set f (body.eraseIdx i)} then
        throw (IO.userError "missing output block")
  for w in [:65536] do input w 0 2
  for p in ([-2147483648,-1,0,1,131071,131072,2147483647] : List Int) do
    for n in ([-2147483648,-1,0,1,2,4,65536,65537,2147483647] : List Int) do
      input 0x80989ff0 p n
  for maxPages in [1,3] do
    for cap in [65536,131071,131072,196608] do
      for mutable in [false,true] do
        for p in [0,1027,65535,65536,4294967295] do
          for n in [0,1,2,64509,64510,65536,65537,131072] do
            let grow := decide ((p+n+65535)/65536 ≤ min maxPages (cap/65536))
            report ⟨⟨1,grow,mutable,true⟩,cap,p,n⟩
  -- Synthetic failure flags exercise unreachable-on-this-engine failures too.
  for n in [1,65536] do
    for g in [false,true] do
      for u in [false,true] do
        for w in [false,true] do
          report ⟨⟨1,g,u,w⟩,memoryLimit,1027,n⟩

end ReadHelpers.Controls
