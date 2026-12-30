import ReadChannel.Progress
namespace ReadChannel
open CsvRead ReadProvider

namespace Controls
open ReadProvider.Example

def pair : Pair := ⟨handle,⟨43,7⟩⟩
def change : Edit := ⟨(1,[98]),some 8⟩

def context (name : String) (roots : List Path) (budget : Nat) : Scope :=
  ⟨pair,0,tree,[],Sample.obj.path,name,{},⟨name.toUTF8.data.toList,roots,false⟩,budget⟩

def testPlan (xs : Bytes) : List IO.Progress :=
  xs.map (fun x => .chunk 3 [x])

def live (xs : Bytes) (mode : Nat) : List Event :=
  let offset := if mode = 2 then xs.length / 2 else 0
  let edits := if mode = 0 then [] else [Event.edit change]
  script pair (testPlan (xs.take offset)) ++ edits ++
    script pair (testPlan (xs.drop offset)) ++ stop pair true

def result : Option ReadStartup.Result → List Int
  | some (.guest (.ran _ o (.ok ys))) =>
    [0,Int.ofNat o.spent] ++ ys.map (fun x => Int.ofNat x.toNat)
  | some (.guest (.ran _ o .fuel)) => [801,o.spent]
  | some (.guest (.ran _ o (.hostError k))) => [-Int.ofNat k,o.spent]
  | _ => []

def row (v : List Int) : IO Unit := do
  if v.isEmpty then throw (IO.userError "missing guest outcome")
  ReadRuntime.Controls.row v

def arena := ReadRuntime.Cases.basic.arena

def cases (s : ReadStartup.Subject) : IO Unit := do
  let denied := context "a/b" [[[97,97]]] 10
  let missing := context "a/missing" [[[97]]] 10
  row (result (assess s files {} denied.request arena 10
    (.resolved "a/b" (absolute Sample.obj.path) none)))
  row (result (assess s files {} missing.request arena 10 (.missing "a/missing")))
  let mut controls := 0
  let mut runs := 0
  for line in ← IO.FS.lines "plans.tsv" do
    let some (spelling::group::mode::chunk::budget::bytes) :=
      (line.splitOn "\t").mapM String.toNat? | throw (IO.userError "plan")
    let some name := ["a/b","a//b","a/./b"][spelling]? | throw (IO.userError "path")
    let some roots := [ReadProvider.Controls.roots[0]!,ReadProvider.Controls.roots[2]!,
      ReadProvider.Controls.roots[3]!][group]? | throw (IO.userError "grants")
    unless bytes.all (· < 256) && chunk > 0 && mode ≤ 2 do throw (IO.userError "fields")
    let xs := bytes.map Nat.toUInt8
    let d := context name roots budget
    let events := live xs mode
    let finish := assessClosed s d arena xs
    row (result (finish events))
    unless (result (finish (schedule pair [] (testPlan xs) false))) == [-404,0] do
      throw (IO.userError "partial read")
    let bad := {pair with writer := pair.reader}
    let badKey := {pair with writer := ⟨43,9⟩}
    for edited in [denied,{d with changes:=[change]},{d with changes:=[change,⟨(1,[98]),some 7⟩]},
        {d with pair:=bad},{d with pair:=badKey},{d with budget:=2^64},
        {d with queryName:="mismatch"},{d with request.roots:=[[[46,46]]]}] do
      if (accept s edited events).isSome then throw (IO.userError "precheck")
      controls := controls+1
    for altered in [events.dropLast,events++[.edit change],
        [.read (handle,.ask 1),.read (handle,.bytes [])],
        .send handle [1]::events,.read (pair.writer,.ask 1)::events,
        .send pair.writer []::events,.seal pair.writer :: events] do
      if (finish altered).isSome then throw (IO.userError "changed evidence")
      controls := controls+1
    if (assessClosed s d arena (xs++[0]) events).isSome then throw (IO.userError "source")
    controls := controls+1
    runs := runs+1
  row [runs,controls]

def letters : List Event :=
  [.send pair.writer [65],.send pair.writer [65,66],.send handle [65],.seal pair.writer,
   .read (handle,.ask 1),.read (handle,.ask 2),.read (handle,.bytes [65]),
   .read (handle,.bytes [65,66]),.read (handle,.bytes []),.read (handle,.retry),
   .read (handle,.error),.read (handle,.release),.read (handle,.abort),.edit change]

def prefixes : IO Unit := do
  for n in [:5] do
    for es in ReadProvider.Controls.words letters n do
      match run pair initial es with
      | none => row [-1]
      | some q =>
        row ([ReadProvider.Controls.phase q.io.phase,if q.sealed then 1 else 0,
          Int.ofNat q.io.kept.length] ++ ReadProvider.Controls.values (q.io.kept ++ q.io.rest))

end Controls

end ReadChannel
