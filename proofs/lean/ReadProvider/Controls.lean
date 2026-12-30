import ReadProvider.Relocate
import ReadRuntime.Controls

namespace ReadProvider.Controls
open CsvRead ReadRuntime Example

def row := ReadRuntime.Controls.row
def values (xs : Bytes) := xs.map (fun x => Int.ofNat x.toNat)

def words {α} (letters : List α) : Nat → List (List α)
  | 0 => [[]]
  | n+1 => letters.flatMap fun x => (words letters n).map (x :: ·)

def components : Path := [[97],[97,97],[98],[255],[46,97]]
def paths := [[]] ++ words components 1 ++ words components 2

def grants : IO Unit := do
  for p in paths do
    unless parse (absolute p) == some p do throw (IO.userError "path codec")
    for x in paths do
      for y in paths do
        let pick := first p [x,y]
        let n := if pick == some x then 1 else if pick == some y then 2 else 0
        row [0,n]

def alphabet : List IO.Progress :=
  [.chunk 8 [65],.chunk 8 [10,0],.chunk 8 [13,255,44],.retry 8]

def scripted : IO Unit := do
  for n in [:6] do
    for plan in words alphabet n do
      let log := IO.schedule handle plan
      let xs := IO.bytes plan
      for ok in [false,true] do
        let events := log ++ (if ok then IO.eof handle else IO.fail handle)
        let some t := IO.replay Sample.obj.path handle xs events | throw (IO.userError "read")
        let calls := events.countP fun e => match e.2 with
          | .ask _ => true
          | _ => false
        match t with
        | .complete _ ys => row ([1,1,Int.ofNat calls] ++ values ys)
        | .interrupted _ ys => row ([1,0,Int.ofNat calls] ++ values ys)
        | .unopened => throw (IO.userError "open")

def roots : List (List Path) := [[[[97]]],[[[97,97]]],[[[97],[98]]],[[[97,97]],[[97]]]]

def samples : List Bytes := [[],[10],[13],[97,44,98,10,120,10],[0,44,13,255],[255,0],[1,2,3]]

def readEvidence (name : String) (permit : Bool) (xs : Bytes) : Evidence :=
  let chunks := xs.map (fun byte => IO.Progress.chunk 4 [byte])
  if name = "a/missing" then .missing name
  else if permit then fixture name Sample.obj.path handle chunks
  else .resolved name (absolute Sample.obj.path) none

def trial (s : ReadStartup.Subject) : IO Unit := do
  for auth in roots do
    for name in ["a/b","a/./b","a//b","a/missing"] do
      let r : Request := ⟨name.toUTF8.data.toList,auth,false⟩
      for xs in samples do
        let f := {files with source := fun _ => xs}
        let e := readEvidence name (r.allows Sample.obj.path) xs
        for b in [0,xs.length,xs.length+1,10] do
          match assess s f {} r Cases.basic.arena b e with
          | some (.guest (.ran _ o (.ok ys))) => row ([2,0,Int.ofNat o.spent] ++ values ys)
          | some (.guest (.ran _ o .fuel)) => row [2,801,o.spent]
          | some (.guest (.ran _ o (.hostError k))) => row [2,-Int.ofNat k,o.spent]
          | _ => throw (IO.userError "unexpected assessment")

def ops : List IO.Record :=
  [(handle,.ask 0),(handle,.ask 1),(handle,.ask 4),(handle,.ask 9223372036854775808),
   (handle,.retry),(handle,.bytes []),(handle,.bytes [65]),(handle,.bytes [65,66]),
   (handle,.bytes [66]),(handle,.error),(handle,.abort),(handle,.release),
   (⟨41,7⟩,.ask 1),(⟨42,8⟩,.error)]

def phase : IO.Phase → Int
  | .idle => 0
  | .pending n => n
  | .ended false => 5
  | .ended true => 6
  | .closed false => 7
  | .closed true => 8

def prefixTests : IO Unit := do
  for n in [:5] do
    for es in words ops n do
      match IO.run handle (IO.start [65,66]) es with
      | none => row [3,-1]
      | some q => row ([3,phase q.phase] ++ values q.kept)

def changes : List Edit := [⟨(0,[97]),some 1⟩,⟨(0,[97]),none⟩,⟨(1,[98]),some 9⟩,
  ⟨(1,[98]),none⟩,⟨(1,[99]),some 7⟩,⟨(9,[98]),none⟩]

def edits : IO Unit := do
  for n in [:4] do
    for delta in words changes n do
      let f := {files with changes := delta}
      for what in [Open.failed,.held handle (IO.fail handle),.held ⟨42,6⟩ (IO.fail handle),
          .held handle (IO.schedule handle parts ++ IO.eof handle),
          .held handle [(handle,.ask 1)]] do
        let e := Evidence.resolved "a/b" (absolute Sample.obj.path) (some what)
        let res := (observe f {} Sample.request 7 e).map (·.tx)
        row [4,match res with
          | none => -1
          | some .unopened => 0
          | some (.interrupted ..) => 1
          | some (.complete ..) => 2]

def controls (s : ReadStartup.Subject) : IO Unit := do
  unless ReadStartup.accepts s do throw (IO.userError "subject")
  grants
  scripted
  trial s
  prefixTests
  edits

end ReadProvider.Controls
