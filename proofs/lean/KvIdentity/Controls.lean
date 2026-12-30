import KvIdentity.Visibility
namespace KvIdentity.Controls
open KeyValue
open Lean (Json toJson)

def bytes (s : String) := s.toUTF8.data.toList
def row := ReadDisclosure.Controls.row
def binary (bs : Octets) := toJson (bs.map UInt8.toNat)

def key : Nat → Octets
  | 1 => [47,255]
  | 2 => [17,200]
  | _ => [0,0]

def values : Nat → Octets
  | 1 => [255,0,13]
  | 2 => [0]
  | 3 => [4,5]
  | _ => []

def dirs : Directory :=
  ⟨0,(fun k => match k with
    | 0 => some []
    | 1 => some [bytes "a"]
    | 2 => some [bytes "b"]
    | _ => none),[⟨(0,bytes "a"),some 1⟩,⟨(0,bytes "b"),some 2⟩],[]⟩

def grants (style : Nat) (read : Bool) : List Grant :=
  let a : Grant := ⟨"db",[bytes "a"],1⟩
  let b : Grant := ⟨"db",[bytes "b"],2⟩
  match style with
  | 0 => []
  | 1 => if read then [a] else []
  | 2 => if read then [] else [a]
  | 3 => [a,b]
  | 4 => if read then [b] else [a]
  | 5 => if read then [a] else [b]
  | 6 => [b,a]
  | _ => [{a with label := "xy"},a,{b with label := "é"}]

def fixture (ds : Nat → Digest) (n g state : Nat) (k : Kind) : Session :=
  let x : Context := ⟨dirs,grants g true,grants g false,fun bs =>
    ds (if bs == key 1 then 1 else if bs == key 2 then 2 else 0)⟩
  let name := stem (ds n)
  let db : Disk := ⟨fun addr =>
    let find := fun (root idx : Nat) r =>
      if addr = site ⟨root,name⟩ r && (state.testBit (idx%2) == (root == 1)) then
        some (File.mk (idx+10) [idx.toUInt8,255,17])
      else none
    find 1 0 .value <|> find 1 1 .temp <|> find 2 2 .value <|> find 2 3 .temp,20⟩
  let ns := if n = 2 then "é" else if n = 3 then "xy" else "db"
  let q : Packet := ⟨List.replicate 1024 0,bytes ns,key n,values n,fun _ => []⟩
  start x q {} db k

def contents (name : Octets) (d : Disk) : Json :=
  toJson (([1,2] : List Nat).flatMap fun id =>
    [Role.value,.temp].map fun r =>
      match d.files (site ⟨id,name⟩ r) with
      | none => Json.null
      | some f => Json.arr #[toJson f.id,binary f.bytes])

def signal (k : Kind) (r : Receipt) : List Json :=
  toJson "entry" :: match observeEntry r with
    | none => []
    | some (code,count) => [Json.arr #[toJson "sigil_runtime::ffi",toJson "TRACE",
        toJson "ffi_shim_exit",toJson k.importName,toJson code,toJson count]]

def allow : Review := ⟨.allow,.allow,.allow,.allow,.allow⟩

def guest (b : Package) (ds : Nat → Digest) (on : Bool) (n g state m : Nat) (k : Kind) :
    IO Unit := do
  let i := fixture ds n g state k
  let some r := i.guestRun b | throw (IO.userError "guest")
  let some y := inspect b i i.tickets | throw (IO.userError "inspection")
  unless y.returned == some r.code && r == i.result &&
      (KvIdentity.compare b {} i i.tickets).isNone &&
      KvIdentity.compare b allow i i.tickets == some (visible r) do
    throw (IO.userError "report")
  let data := if k == .get && r.code ≥ 0 then returned i.request r else []
  row [toJson n,toJson g,toJson state,toJson m,toJson r.code,binary data,
    contents (stem (ds n)) y.disk,toJson (if on then signal k r else [])]

def scenarios : List (Kind × Service) :=
  [(.put,{}),(.put,{openOK := false}),(.put,{turns := [.interrupted,.quota 0]}),
   (.put,{turns := [.zero]}),(.put,{turns := [.quota 0,.failed]}),
   (.put,{turns := [.quota 1,.zero]}),(.put,{renameOK := false}),
   (.put,{renameOK := false,cleanupOK := false}),(.get,{}),(.get,{readFailure := some 1}),
   (.get,{resource := {canCopy := false}}),(.get,{resource := {canBump := false}}),
   (.get,{resource := {canGrow := false}}),(.delete,{}),(.delete,{deleteOK := false})]

def cuts (b : Package) (ds : Nat → Digest) (state : Nat) (k : Kind) (v : Service) : IO Unit := do
  let i := {fixture ds 1 3 state k with service := v}
  let all := i.tickets
  let mut steps : List Json := []
  let mut mutations := 0
  for n in List.range (all.length+1) do
    let log := all.take n
    let some y := inspect b i log | throw (IO.userError "lost prefix")
    unless (KvIdentity.compare b allow i log).isSome == (n == all.length) do
      throw (IO.userError "premature comparison")
    steps := Json.arr #[toJson y.returned,contents (stem (ds 1)) y.disk,toJson y.disk.next,
      toJson y.memory.bump,toJson y.memory.memory.length] :: steps
    if h : n < all.length then
      let t := all[n]
      let bad := fun a => (inspect b i (all.set n a)).isNone
      unless bad ⟨.reply 777 none,[]⟩ do throw (IO.userError "forged event")
      mutations := mutations+1
      for (use,j) in t.touches.zipIdx do
        for other in [{use with address := (9,[])},{use with before := some 88},
            {use with after := some 88},{use with role := if use.role == .temp then .value else .temp}] do
          unless bad {t with touches := t.touches.set j other} do
            throw (IO.userError "forged site or lifetime")
          mutations := mutations+1
  unless (inspect b i (all ++ [⟨.enter,[]⟩])).isNone do throw (IO.userError "extra")
  row [toJson state,toJson k.importName,toJson steps.reverse,toJson mutations]

def changes (b : Package) (ds : Nat → Digest) : IO Unit := do
  let mut allows := []
  let mut rejected := 0
  let mut decisions := 0
  for k in [Kind.put,.get,.delete] do
    let i := fixture ds 1 3 3 k
    let x := i.context
    let a := bytes "a"
    let bSite := (0,bytes "b")
    let parent := (0,a)
    let s : Slot := ⟨1,stem (ds 1)⟩
    let target := site s .value
    let tmp := site s .temp
    let pass := fun c => (inspect b {i with context := c} i.tickets).isSome
    let change := fun edits => pass {x with dirs := {dirs with changes := edits}}
    let bad : Grant := ⟨"db",[bytes "a"],2⟩
    let wrong : Grant := ⟨"db",[bytes "b"],1⟩
    let pickFirst := fun g => pass {x with reads := g::x.reads,writes := g::x.writes}
    allows := allows ++ [pass x,change [⟨bSite,none⟩],change [⟨parent,none⟩],
      change [⟨parent,none⟩,⟨parent,some 1⟩],change [⟨target,none⟩],
      change [⟨tmp,none⟩],pickFirst bad,pickFirst wrong,
      pass {x with reads := x.reads.reverse},pass {x with writes := x.writes.reverse},
      pass {x with reads := x.reads ++ [bad],writes := x.writes ++ [bad]}]
    for (v,n) in b.usage.zipIdx do
      unless (inspect {b with usage := b.usage.set n (v+1)} i []).isNone do
        throw (IO.userError "use")
      rejected := rejected+1
    unless (inspect {b with parent := {b.parent with uses := []}} i i.tickets).isNone do
      throw (IO.userError "binding")
    for mask in List.range 32 do
      let bit := fun n => if mask.testBit n then ReadDisclosure.Decision.allow else .pending
      let p : Review := ⟨bit 0,bit 1,bit 2,bit 3,bit 4⟩
      unless (KvIdentity.compare b p i i.tickets).isSome == (mask == 31) do
        throw (IO.userError "disclosure")
      decisions := decisions+1
  row [toJson allows,toJson rejected,toJson decisions]

def controls (b : Package) (ds : Nat → Digest) : IO Unit := do
  for on in [true,false] do
    for n in List.range 4 do
      for g in List.range 8 do
        for state in List.range 4 do
          for (k,m) in [Kind.put,.get,.delete].zipIdx do guest b ds on n g state m k
  for state in List.range 4 do
    for (k,v) in scenarios do cuts b ds state k v
  changes b ds

end KvIdentity.Controls
