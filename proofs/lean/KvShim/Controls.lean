import KvShim.Sequence

namespace KvShim.Controls

open KeyValue
open KvIdentity (Session stamp)
open KvIdentity.Controls (fixture row binary contents allow scenarios)
open Lean (Json toJson)
open WriteShim (Signal)

def digest := KvIdentity.Witness.fixture
def locate (r : Route) := routes.findIdx (· == r)

def events (out : Report) := out.signals.map fun (k,s) =>
  match s with
  | .entryAllowed => toJson "entry"
  | .exit code n => Json.arr #[toJson "sigil_runtime::ffi",toJson "TRACE",
    toJson "ffi_shim_exit",toJson k.importName,toJson code,toJson n]

def guest (b : Package) (on : Bool) (n g state m : Nat) (k : Kind) : IO Unit := do
  let i := fixture digest n g state k
  let some out := execute b.program i ⟨on,true,true⟩ bound | throw (IO.userError "guest")
  let some y := inspect b i out.path i.tickets | throw (IO.userError "inspect")
  let r := out.receipt
  unless i.guestRun b.parent == some r && y.returned == some r.code do
    throw (IO.userError "mismatch")
  let data := if k == .get && r.code ≥ 0 then returned i.request r else []
  row [toJson n,toJson g,toJson state,toJson m,toJson r.code,binary data,
    contents (KvIdentity.stem (digest n)) y.disk,toJson (events out)]

def paths (b : Package) : IO Unit := do
  for r in routes do
    let some vs := walk b.program r bound | throw (IO.userError "path")
    unless walk b.program r vs.length == some vs &&
        (walk b.program r (vs.length-1)).isNone &&
        tags vs == sequence r && discipline r (tags vs) do
      throw (IO.userError "path controls")
    row [toJson (locate r),toJson (vs.map Visit.pc)]

def cuts (b : Package) (i : Session) : IO Unit := do
  let d := evidence i
  let h := WriteShim.Hooks.mk true true true
  let some out := execute b.program i h bound | throw (IO.userError "execution")
  unless prepared i && out == expected i h && i.guestRun b.parent == some out.receipt do
    throw (IO.userError "meaning")
  let vs := out.path
  let mut rows := []
  for n in List.range (vs.length+1) do
    let seen := vs.take n
    let log := stamp i.disk (current i seen)
    let done := n == vs.length
    let some y := inspect b i seen log | throw (IO.userError "cut")
    let partialResult := evaluate d (tags seen)
    unless y.returned.isSome == done && partialResult.isSome == done &&
        (compare b allow i h seen log).isSome == done &&
        (compare b {} i h seen log).isNone &&
        (inspect b i (seen ++ [⟨(99,99),.returned⟩]) log).isNone &&
        (inspect b i seen (log ++ [⟨.enter,[]⟩])).isNone do
      throw (IO.userError "pending")
    rows := (log.length,(signalsAt h i seen).length)::rows
  for mask in List.range 8 do
    let x := WriteShim.Hooks.mk (mask.testBit 0) (mask.testBit 1) (mask.testBit 2)
    unless execute b.program i x bound == some (expected i x) do
      throw (IO.userError "filter")
  row [toJson (locate d.route),toJson out.receipt.code,toJson rows.reverse]

def sizes (b : Package) : IO Unit := do
  let m : Input := ⟨List.replicate page 0,1028,true⟩
  for n in [0,1,64508,64509,65536,130044,130045,196608,5242880,5242881] do
    let bs : Bytes := List.replicate n 0
    if n > valueCap then
      let i := fixture digest 1 3 3 .get
      let db : Store := fun _ => ⟨some bs,none⟩
      let some y := runAt b.program i.context i.request {} db ⟨true,true,true⟩ bound |
        throw (IO.userError "large walk")
      unless y.path == visits .large && y.receipt.code == -413 &&
          y.signals == [(.get,.entryAllowed)] do throw (IO.userError "post-read cap")
    for limit in [65536,65537,131071,131072,196608,5243908,5308416] do
      let r : Resource := {budget := limit}
      let answer : Int := match (deliver m r bs).1 with
        | .delivered => 0
        | .large => -413
        | .copyFailed => -500
        | _ => 1
      row [toJson n,toJson limit,toJson answer]

def changes (b : Package) : IO Unit := do
  let mut n := 0
  for (fn,k) in b.program.zipIdx do
    for ((t,e),pc) in fn.zipIdx do
      for newPair in [(if t = .pass then Tag.output else Tag.pass,e),
          (t,if e = .impossible then Edge.ret else Edge.impossible)] do
        let edited := {b with program := b.program.set k (fn.set pc newPair)}
        if linked edited then throw (IO.userError "replaced block")
        n := n+1
  if linked {b with parent := {b.parent with usage := []}} then throw (IO.userError "parent")
  let i := fixture digest 1 3 3 .put
  for changed in [{i with input := {i.input with bump := 2147483648}},
                  {i with input := {i.input with bump := i.input.memory.length+1}},
                  {i with service := {resource := {budget := 1}}},
                  {i with service := {resource := {budget := 1073741825}}}] do
    if (inspect b changed [] []).isSome then throw (IO.userError "size guard")
  row [toJson n,toJson 1,toJson 4]

def controls (b : Package) : IO Unit := do
  unless linked b do throw (IO.userError "unlinked")
  for on in [true,false] do
    for n in List.range 4 do
      for g in List.range 8 do
        for state in List.range 4 do
          for (k,m) in [Kind.put,.get,.delete].zipIdx do guest b on n g state m k
  sizes b
  paths b
  for state in List.range 4 do
    for (k,v) in scenarios do
      cuts b {fixture digest 1 3 state k with service := v}
  for k in [Kind.get,.put,.delete] do
    let base := fixture digest 1 3 3 k
    cuts b {base with input := {base.input with exports := false}}
    cuts b {base with ptr := -1}
    -- The final pair can itself be invalid UTF-8. Test the key
    -- independently by preserving "db" and truncating the next slice.
    cuts b {base with ptr := base.input.memory.length.toInt32-2}
    cuts b {base with input := {base.input with memory := base.input.memory.take 1027, bump := 1027}}
    cuts b (fixture digest 1 0 3 k)
  cuts b {fixture digest 1 3 3 .put with len := 3}
  changes b

end KvShim.Controls
