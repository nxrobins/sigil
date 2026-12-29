import WriteIdentity.Guest

namespace WriteIdentity.Controls
open FileWrite
open ReadProvider (absolute Edit)
open HostOperations (Package)
open Lean (toJson)

def bytes (s : String) := s.toUTF8.data.toList

def directory := [bytes "out"]
def data := directory ++ [bytes "data"]
def sibling := [bytes "out2"]

def job (name : String) (g : Nat) : Job :=
  ⟨List.replicate 1024 0,bytes name,if g = 1 ∨ g = 5 then [directory] else [],
    match g with
    | 2 => [sibling]
    | 3 => [directory]
    | 4 => [data]
    | 5 => [sibling,data,directory]
    | _ => []⟩

def system (leaf : String) (old : Bool) : System :=
  let names : Names
    | 0 => some []
    | 1 => some directory
    | 2 => some (directory ++ [bytes leaf])
    | 3 => some sibling
    | 4 => some (directory ++ [bytes "fold"])
    | 5 => some (directory ++ [bytes "a"])
    | 6 => some (sibling ++ [bytes "dat"])
    | _ => none
  let entries : List Edit :=
    [⟨(0,bytes "out"),some 1⟩,⟨(0,bytes "out2"),some 3⟩,⟨(1,bytes "fold"),some 4⟩,
     ⟨(1,bytes "a"),some 5⟩,⟨(3,bytes "dat"),some 6⟩]
  ⟨0,names,entries ++ (if old then [⟨(1,bytes leaf),some 2⟩] else []),[],
    fun k => if k = 6 then some (bytes "sentinel") else
      if k = 2 ∧ old then some [17,34,200,42] else none⟩

def handle (leaf : String) (old : Bool) : Handle :=
  ⟨7,directory ++ [bytes leaf],1,2,if old then .truncate else .create⟩

def names := ["out/data","out//dat","out/dat/","out/da/.","out/éé",
  "out/fold","nil/data","out/a/..","filename"]

def leafName (n : Nat) :=
  match n with
  | 1 | 2 => "dat"
  | 3 => "da"
  | 4 => "éé"
  | _ => "data"

def observation (n g : Nat) (old : Bool) : Observation :=
  let name := names[n]!
  match n with
  | 6 | 8 => .missing name
  | 7 => .noName name (absolute (directory ++ [bytes "a"]))
  | _ =>
    let a := if g = 3 ∨ g = 5 ∨ (g = 4 ∧ n = 0) then
      (if n = 5 then Attempt.failed else .opened (handle (leafName n) old))
      else .denied
    .resolved name (absolute directory) 2 a

def row := ReadDisclosure.Controls.row

def compare (b : Package) (n g : Nat) (old : Bool) (xs : Bytes) : IO Unit := do
  let j := job names[n]! g
  let f := system (leafName n) old
  let some r := assess b f j (observation n g old) xs [] | throw (IO.userError "missing report")
  let saved := ledger f.files r.journal
  unless saved 6 == f.files 6 && r.memory == (j.input xs).mem && r.bump == (j.input xs).bump do
    throw (IO.userError "frame")
  row [toJson n,toJson g,toJson old,toJson (xs.map UInt8.toNat),toJson r.value,
    toJson ((saved 2).map (List.map UInt8.toNat))]

def sessions (b : Package) (old : Bool) (xs : Bytes) (ts : List Turn) : IO Unit := do
  let j := job "out/data" 5
  let f := system "data" old
  let e := observation 0 5 old
  let some (.found d (.opened h)) := observe f j e | throw (IO.userError "open")
  let some r := assess b f j e xs ts | throw (IO.userError "report")
  let a := serve d.obj xs ts
  let log := tag h a.events
  let check := screen b f j e xs
  let mut good := true
  for i in List.range (log.length + 1) do
    let part := log.take i
    let some (dst,fd,q) := check part | throw (IO.userError "missing prefix")
    let endState := match q with
      | .stopped status => status == a.status && i == log.length
      | _ => i != log.length
    let bytesNow := writes (part.map Ticket.event)
    let saved := ledger f.files (fragment "out/data" d (part.map Ticket.event))
    good := good && dst == d && fd == h && endState && saved 2 == some bytesNow &&
      saved 6 == f.files 6 && decide (bytesNow <+: xs)
    if idx : i < log.length then
      good := good && (check (log.set i {log[i] with token := 8})).isNone &&
        (check (log.set i ⟨7,.reply 666⟩)).isNone
  let saved := ledger f.files r.journal
  row [toJson old,toJson (xs.map UInt8.toNat),toJson log.length,toJson r.value,
    toJson ((saved 2).map (List.map UInt8.toNat)),toJson (exits xs.length r.journal),
    toJson good,toJson (check (log ++ [⟨7,.reply r.value⟩])).isNone]

def checks (b : Package) (old : Bool) : IO Unit := do
  let h := handle "data" old
  let f := system "data" old
  let j := job "out/data" 5
  let seen := fun (fd : Handle) =>
    Observation.resolved "out/data" (absolute directory) 2 (.opened fd)
  let start := fun f j e => (screen b f j e [1] []).isSome
  let test := fun fd => start f j (seen fd)
  let change := fun changes => start {f with changes} j (seen h)
  let parent := (0,bytes "out")
  let slot := (1,bytes "data")
  let same := fun name => (hasParent name && (leafOf name).isSome)
  let values := [
    test h,change [⟨(3,bytes "dat"),none⟩],same "./data//",same "/file///",
    test {h with key := 3},test {h with parent := 3},test {h with path := directory},
    test {h with mode := if old then .create else .truncate},
    start f (job "out/data" 1) (seen h),start f (job "out/data" 2) (seen h),
    start f {j with writes := [[[]]]} (seen h),start f {j with before := []} (seen h),
    start f {j with writes := List.replicate 257 directory} (seen h),
    start f (job "out/fold" 3) (seen h),
    start f j (.resolved "out/data" (bytes "/out/") 2 (.opened h)),
    start f j (.resolved "out/data" (absolute sibling) 2 (.opened h)),
    change [⟨parent,none⟩,⟨parent,some 1⟩],change [⟨slot,none⟩,⟨slot,if old then some 2 else none⟩],
    change [⟨(3,bytes "link"),some 2⟩],change [⟨(2,bytes "child"),none⟩],
    (screen {b with uses := []} f j (seen h) [] []).isSome,
    (screen b f j (seen h) [1] [⟨7,.offer ⟨data,3⟩ [1]⟩]).isSome,
    (screen b f j (seen h) [1] [⟨7,.offer ⟨data,2⟩ [2]⟩]).isSome,
    same "filename",same "////////",same "out/a/..",same "./././//"]
  row [toJson old,toJson values]

def controls (b : Package) : IO Unit := do
  for n in List.range 9 do
    for g in List.range 6 do
      for old in [false,true] do
        for xs in [[],[0],[255,0,13,10,65]] do compare b n g old xs
  for old in [false,true] do
    checks b old
    for xs in [[],[0],[255,0,13,10,65]] do
      for ts in [[],[.interrupted],[.quota 0,.interrupted],[.zero],[.failed],
          [.quota 0,.failed],[.quota 0,.zero],[.quota 1,.interrupted,.quota 0,.failed]] do
        sessions b old xs ts

end WriteIdentity.Controls
