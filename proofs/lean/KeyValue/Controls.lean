import KeyValue.Examples

namespace KeyValue.Controls
open Example

def strings : Nat → List Bytes
  | 0 => [[]]
  | k+1 => [0,10,13,255].flatMap fun b => (strings k).map (b :: ·)

def chunk (xs : Bytes) : List Int := ↑xs.length :: xs.map (fun b => ↑b.toNat)
def opt : Option Bytes → List Int
  | none => [-1]
  | some xs => chunk xs

def encode : Act → List Int
  | .requestRead => [100]
  | .readEnd bs ok => 101 :: (if ok then 1 else 0) :: chunk bs
  | .growTo n => [102,↑n]
  | .bumpTo n => [103,↑n]
  | .copyTo p bs => 104 :: ↑p :: chunk bs
  | .openTemp => [105]
  | .truncate => [106]
  | .handle e =>
    match e with
    | .offer o bs => 107 :: ↑o.key :: chunk bs
    | .commit o bs => 108 :: ↑o.key :: chunk bs
    | .interrupted => [109]
    | .zero => [110]
    | .failed => [111]
    | .drop o => [112,↑o.key]
    | .reply code => [113,code]
  | .rename => [114]
  | .publish => [115]
  | .cleanup => [116]
  | .cleaned => [117]
  | .remove => [118]
  | .deleted => [119]

def entry : Entry → List Int
  | .enter => [120]
  | .grant i s => [121,match s with | some k => ↑k.root | none => -1] ++ chunk i.key
  | .action s e => ↑s.root :: encode e
  | .reply code n => [122,code,match n with | none => -1 | some k => ↑k]

def off (k : Kind) : Policy :=
  if k = .get then {permissions with reads := []} else {permissions with writes := []}

def styles (xs : Bytes) : List (Kind × Policy × Service × Cell) :=
  let c := base slot
  let body : Cell := ⟨some xs,some [99]⟩
  let blank : Cell := ⟨none,some [99]⟩
  [(.put,permissions,service,c),
   (.put,permissions,{turns := [.zero]},c),
   (.put,permissions,{turns := [.quota 0,.failed]},c),
   (.put,permissions,{renameOK := false},c),
   (.put,permissions,{renameOK := false,cleanupOK := false},c),
   (.put,permissions,{openOK := false},c),
   (.put,off .put,service,c),
   (.get,permissions,service,body),
   (.get,permissions,{readFailure := some 2},body),
   (.get,permissions,{resource := {canCopy := false}},body),
   (.get,off .get,service,body),
   (.get,permissions,service,blank),
   (.delete,permissions,service,body),
   (.delete,permissions,service,blank),
   (.delete,permissions,{deleteOK := false},body),
   (.delete,off .delete,service,body)]

def observations (t : Trio) : IO Unit := do
  for xs in (List.range 5).flatMap strings do
    let q := {packet xs with pad := fun _ => [55,66,77,88]}
    let some all := series t q permissions service base | throw (IO.userError "missing series")
    unless all.write.code == 0 && all.read.code == pack 1028 xs.length &&
        returned (q.request .get) all.read == xs && all.remove.code == 0 &&
        all.missing.code == -404 do throw (IO.userError "cross-call mismatch")
    for ((k,p,v,c),id) in (styles xs).zipIdx do
      let db := replace base slot c
      let some res := enter t q p v k db | throw (IO.userError "guest refused")
      let seen := observe db res.journal
      unless seen ⟨7,slot.name⟩ == base slot && seen ⟨9,slot.name⟩ == base slot &&
          seen ⟨2,[0]⟩ == base slot do throw (IO.userError "unselected file changed")
      let i := q.input k
      let out := guest i res.journal
      unless out.memory.take i.bump == i.memory.take i.bump do
        throw (IO.userError "guest input changed")
      let row := [Int.ofNat id,res.code,↑out.bump] ++ chunk xs ++
        opt (seen slot).published ++ opt (seen slot).temporary ++
        chunk (out.memory.drop i.bump) ++ res.journal.flatMap entry
      IO.println ("[" ++ String.intercalate "," (row.map toString) ++ "]")

end KeyValue.Controls
