import WriteShim.Filters
import WriteIdentity.Contract

namespace WriteShim.Controls
open FileWrite
open WriteIdentity.Controls (system job names leafName observation row data)
open Lean (toJson Json)

def render : Signal → Json
  | .entryAllowed => toJson "entry"
  | .exit v n => Json.arr #[toJson "sigil_runtime::ffi",toJson "TRACE",toJson "ffi_shim_exit",
      toJson "fs_write",toJson v,toJson n]

def reviewed : Policy := ⟨.allow,.allow,.allow,.allow,.allow⟩

def input (n g : Nat) (old : Bool) (xs : Bytes) : Session :=
  ⟨system (leafName n) old,job names[n]! g,observation n g old,xs,[]⟩

def compare (b : Package) (enabled : Bool) (f n g : Nat) (old : Bool) (xs : Bytes) : IO Unit := do
  let x : Hooks := ⟨enabled,f % 2 == 1,2 ≤ f⟩
  let base := input (if n == 9 then 0 else n) g old xs
  let j := {base.job with path := [111,117,116,47,100,97,116,255]}
  let bad : Call := ⟨j.request xs,fun _ => .unresolved,fun _ => .other,[]⟩
  let some out := (if n == 9 then execute bad 62 else run b base)
    | throw (IO.userError "no execution")
  let .result result := out.state.reg | throw (IO.userError "missing reply")
  let log := out.state.log
  let saved := WriteIdentity.ledger base.fileSystem.files (erase log)
  let v : View := ⟨result.code,listen x log⟩
  unless saved 6 == base.fileSystem.files 6 && (compareWrite b {} x base).isNone do
    throw (IO.userError "frame or pending disclosure")
  if n == 9 then
    unless (run b {base with job := j}).isNone do throw (IO.userError "utf8")
  else
    unless compareWrite b reviewed x base == some v do throw (IO.userError "view")
  row [toJson f,toJson n,toJson g,toJson old,toJson (xs.map UInt8.toNat),toJson v.code,
    toJson ((saved 2).map (List.map UInt8.toNat)),toJson (v.records.map render)]

def faults : List Call :=
  let dst : Object := ⟨data,2⟩
  let r := (job "out/data" 5).request [17,42,67]
  let c : Call := ⟨r,fun _ => .found dst,fun _ => .opened dst,[]⟩
  let set := fun g => {c with request := {r with guest := g}}
  let pathAt := fun p => set {r.guest with path := p}
  let bodyAt := fun p => set {r.guest with body := p}
  [set {r.guest with memory := none},set {r.guest with bumpExport := false},
   pathAt ⟨-1,0⟩,pathAt ⟨0,-1⟩,pathAt ⟨1,65536⟩,pathAt ⟨0,65537⟩,
   bodyAt ⟨-1,0⟩,bodyAt ⟨0,-1⟩,bodyAt ⟨0,5242880⟩,bodyAt ⟨0,5242881⟩,
   {c with resolve := fun _ => .unresolved},{c with resolve := fun _ => .noName},
   {c with request := {r with writeRoots := []}},{c with openAt := fun _ => .loop},
   {c with openAt := fun _ => .absent},{c with openAt := fun _ => .other},
   c,{c with turns := [.interrupted,.quota 0,.interrupted]},
   {c with turns := [.zero]},{c with turns := [.quota 0,.failed]},
   {c with turns := [.quota 1,.zero]}]

def exercise (c : Call) : IO Unit := do
  let r := normal c
  let n := r.route.blocks.length
  let some out := execute c n | throw (IO.userError "short fuel")
  unless out.state == r.done.state && out.blocks == r.route.blocks && (execute c (n-1)).isNone &&
      erase out.state.log == history c.request c.world c.turns do
    throw (IO.userError "path")
  let saved := WriteIdentity.ledger (fun _ => none) (erase out.state.log)
  row [toJson out.blocks,toJson r.outcome.code,toJson ((saved 2).map (List.map UInt8.toNat)),
    toJson ((listen ⟨true,true,true⟩ out.state.log).map render)]

def checks (b : Package) : IO Unit := do
  let i := input 0 5 false [17,42,67]
  let ok := fun (a : Package) => (run a i).isSome
  let mut rejected := 0
  unless ok b && !ok {b with parent := {b.parent with uses := []}} do
    throw (IO.userError "parent")
  for (fn,idx) in b.blocks.zipIdx do
    for ((op,edge),k) in fn.zipIdx do
      let swap := if op == .pass then Op.entry else .pass
      let adj := if edge == .impossible then ReadHelpers.Edge.ret else .impossible
      for change in [(swap,edge),(op,adj)] do
        if ok {b with blocks := b.blocks.set idx (fn.set k change)} then
          throw (IO.userError "block")
        rejected := rejected + 1
  for (byte,k) in b.uses.zipIdx do
    if ok {b with uses := b.uses.set k (byte+1)} then throw (IO.userError "access")
    rejected := rejected + 1
  let mut policies := 0
  for mask in List.range 32 do
    let bit := fun k => if mask.testBit k then ReadDisclosure.Decision.allow else .pending
    let p : Policy := ⟨bit 0,bit 1,bit 2,bit 3,bit 4⟩
    for flag in [false,true] do
      unless (compareWrite b p ⟨flag,false,false⟩ i).isSome ==
          (mask == 31 || (!flag && mask == 15)) do throw (IO.userError "policy")
      policies := policies + 1
  row [toJson rejected,toJson policies]

def controls (b : Package) : IO Unit := do
  for (enabled,f) in [(true,0),(true,1),(true,2),(true,3),(false,3)] do
    for n in List.range 10 do
      for g in List.range 6 do
        for old in [false,true] do
          for xs in [[],[0],[255,0,13,10,65]] do compare b enabled f n g old xs
  for c in faults do exercise c
  checks b

end WriteShim.Controls
