import ReadStartup.Contract
import ReadRuntime.Controls

namespace ReadStartup.Controls
open CsvRead ReadRuntime CsvRead.Sample

def row := ReadRuntime.Controls.row

def sampleOp (p n : Int) (dir : Bool) : Option Run :=
  if dir then none else some ⟨[],⟨[],if p < 0 ∨ n < 0 then .error .malformed
    else if p ≠ 1024 then .error .forbidden else .data 1024 (List.replicate n.toNat 0)⟩⟩

def callback (e : Callback.Exports) (p n : Int) : IO Unit := do
  let some o := Callback.execute e sampleOp p n | throw (IO.userError "callback")
  let .done _ (some v) := o.state | throw (IO.userError "no result")
  unless (Callback.execute e sampleOp p n (o.blocks.length-1)).isNone do
    throw (IO.userError "short callback")
  row [1,v,o.blocks.count (3,0)]

def trial (s : Subject) (count b : Nat) (xs : Bytes) : IO Unit := do
  let r := {request with roots := List.replicate count [[97]]}
  let h := ReadRuntime.Controls.sample xs
  match launch s {} r h b with
  | some (.guest (.ran _ o (.ok ys))) => row (2 :: 0 :: o.spent :: ys.map (fun x => ↑x.toNat))
  | some (.guest (.ran _ o .fuel)) => row [2,801,o.spent]
  | some (.stopped .grants []) => row [2,3,0]
  | _ => throw (IO.userError "unexpected result")

def boundary (n : Nat) : IO Unit := do
  let t := walk (test {} 1 n) program
  let code ← match t.failed with
    | some .length => pure (8 : Int)
    | some .allocate => pure 10
    | none => pure 13
    | _ => throw (IO.userError "unexpected boundary")
  row [3,code]

def trip (f : Gate → Bool) : IO Unit := do
  let t := walk f program
  let gates := program.map Branch.test
  let k := match t.failed with
    | none => 13
    | some g => gates.idxOf g
  row (4 :: ↑k :: t.blocks.map Int.ofNat)

def controls (s : Subject) : IO Unit := do
  unless accepts s do throw (IO.userError "rejected subject")
  for j in [:s.gates.length] do
    if accepts {s with gates := s.gates.eraseIdx j} then throw (IO.userError "gate")
  for j in [:s.call.length] do
    if accepts {s with call := s.call.eraseIdx j} then throw (IO.userError "call")
  for j in [:s.lookup.length] do
    if accepts {s with lookup := s.lookup.eraseIdx j} then throw (IO.userError "lookup")
  for (v,i) in s.parameters.zipIdx do
    for j in [:v.length] do
      if accepts {s with parameters := s.parameters.set i (v.eraseIdx j)} then
        throw (IO.userError "parameter")
  for (v,i) in s.shim.zipIdx do
    for j in [:v.length] do
      if accepts {s with shim := s.shim.set i (v.eraseIdx j)} then
        throw (IO.userError "shim")
  for m in [Callback.Lookup.missing,.wrong,.found] do
    for g in [Callback.Lookup.missing,.wrong,.found] do
      for p in [-2147483648,-1,0,1024,2147483647] do
        for n in [-2147483648,-1,0,1,3] do
          callback ⟨m,g⟩ p n
  for roots in [1,256,257] do
    for xs in [[],[10],[13],[44,10],[65,0,255,13,66],payload] do
      for b in [0,1,xs.length,xs.length+1,10] do trial s roots b xs
  for n in [1,64511,64512,64513,65535,65536,65537,16776192,16776193,16777216,16777217] do
    boundary n
  for bits in [:8192] do trip (fun k => bits.testBit ((program.map Branch.test).idxOf k))
  for n in [0,64512,64513,16776192,16776193,16777216,16777217,4294967296] do
    for flags in [:2048] do
      let b := flags.testBit
      let c : Config := ⟨b 0,b 1,b 2,b 3,b 4,b 5,b 6,b 7,⟨b 8,b 9,b 10⟩⟩
      trip (test c 256 n)

end ReadStartup.Controls
