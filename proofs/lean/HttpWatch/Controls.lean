import HttpWatch.Probe

namespace HttpWatch.Controls
open HttpHost Listing
open HttpHost.Controls (input parser policy resource tag)
open Probe (admission emit)

def modes := [Mode.full,.failed] ++ (List.finRange 7).map Mode.reply ++
  (List.finRange 7).map Mode.error ++ [.exhausted,.worker,.guardDrop,.body]

def alterations (b : Package) : IO Unit := do
  let mut count := 0
  for row in b.program, i in List.range b.program.length do
    for slot in row, pc in List.range row.length do
      for newSlot in [(if slot.1 = Mark.skip then Mark.reserve else Mark.skip,slot.2),
          (slot.1,slot.2 ++ [99])] do
        let changed := b.program.set i (row.set pc newSlot)
        if linked { b with program := changed } then throw (IO.userError "changed graph")
        count := count + 1
  if linked { b with parent := { b.parent with program := [] } } then
    throw (IO.userError "lost parent")
  emit [↑count,1]

def policyChecks (x : Nat × View) : Bool :=
  let yes : Review := ⟨.allow,.allow,.allow,.allow,.allow⟩
  compare yes (some x) == some x.2 &&
  [{yes with destination := .pending},{yes with fields := .refuse},
   {yes with lateEffects := .pending},{yes with diagnostics := .pending},
   {yes with availability := .refuse},{}].all fun k => (compare k (some x)).isNone

def scenario (b : Package) (k : Kind) (n flags event : Nat) : Option (List Int) := do
  let xs := input k flags
  let bytes := xs ++ [0,0,0]
  let i : KeyValue.Input := ⟨bytes,xs.length,true⟩
  let c := call k i 0 (Int32.ofNat xs.length)
  let p := parser flags
  let g := policy flags
  let v := HttpHost.Controls.peer 307 n flags
  let r := resource flags
  let a := admission (if event = 2 then 64 else 0) (event != 3)
  let header : List Int := [tag k,↑n,↑flags,↑event]
  let .pass q := prepare p g c | do
    guard ((inspect b p g c v r a false [] []).isNone)
    return header ++ [-1]
  let j := subject p g v q false
  let trace := match event with
    | 0 => Probe.schedule j 0
    | 1 => Probe.schedule j 6
    | 4 => [.caller .dropTx,.caller .expire] ++ j.script.map beforeReturn ++ [.caller .dropRx]
    | _ => []
  let e ← resolve a j trace
  let path := blocks e.mode
  let checkResult := inspect b p g c v r a false trace
  let out ← checkResult path
  guard (out.2 = (serve p g c v (a.schedule out.1) r).visible ∧ policyChecks out)
  guard ((checkResult path.dropLast).isNone ∧ (checkResult (path ++ [38])).isNone)
  guard ((resolve a j (trace ++ [.caller .dropRx])).isNone)
  if event = 1 ∨ event = 4 then
    guard (out.2 = ⟨-502,i⟩)
    let some _ := j.script.find? (fun t => (message t).isSome)
      | return header ++ [-2]
    let altered := trace.map fun action => match action with
      | .worker t (some result) => Event.worker t (some (!result))
      | _ => action
    guard ((resolve a j altered).isNone)
  let hits := trace.filter fun action => match action with
    | .worker _ (some true) => true | _ => false
  let drops := trace.filter fun action => match action with
    | .worker _ (some false) => true | _ => false
  return header ++ [↑trace.length,↑path.length,↑out.1,out.2.code,↑out.2.after.bump,
    ↑hits.length,↑drops.length]

def pressure : Option (List Int) := do
  let busy := (List.range 64).flatMap fun i => [Op.add i i,.spawn i]
  let overflow := (List.range 64).map fun i => Op.add (i+64) (i+64)
  let release := (List.range 64).map Op.release
  let clear := (List.range 64).map fun i => Op.compensate (i+64)
  let more := busy ++ overflow
  let p ← replayPool {} more
  let q ← replayPool p release
  let s ← replayPool q clear
  let u ← replayPool s [.add 128 0,.failed 128,.add 129 0,.spawn 129]
  for op in [Op.release 0,.compensate 64,.add 1 1,.add 130 0,.failed 129,.spawn 129] do
    guard ((u.step op).isNone)
  let d : Admission := ⟨busy,64,64,[.release 0],true⟩
  let t ← d.admit
  guard (t.slots[64]? = some .spent)
  guard (({d with between := [.compensate 64]} : Admission).admit.isNone)
  let m : Pool := ⟨[],2^64-1⟩
  guard ((m.step (.add 0 (2^64-1))).isNone)
  return ([p,q,s,u,t].flatMap fun z => [Int.ofNat z.count,Int.ofNat (weight owns z.slots)]) ++ [8]

def controls (b : Package) : IO Unit := do
  if !linked b then throw (IO.userError "package")
  Probe.controls
  for m in modes do
    let some vs := Listing.route b.program m | throw (IO.userError "route")
    if vs != blocks m || sites b.program m vs != marks m then throw (IO.userError "sites")
    emit (Int.ofNat m.fn :: vs.map Int.ofNat)
  for k in [Kind.get,.post,.hdrs,.secret] do
    for n in [0,1,5,6] do
      for flags in [0,5,8,11,12,16,29,30] do
        for event in List.range 5 do
          let some row := scenario b k n flags event | throw (IO.userError "interleaving")
          emit row
  let some row := pressure | throw (IO.userError "slot pressure")
  emit row
  alterations b

end HttpWatch.Controls
