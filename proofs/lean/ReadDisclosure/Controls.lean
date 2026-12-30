import ReadDisclosure.Isolation
import Lean.Data.Json

namespace ReadDisclosure.Controls
open CsvRead ReadRuntime ReadProvider ReadProvider.Example
open Lean (Json toJson)

def row (xs : List Json) := IO.println (Json.arr xs.toArray).compress

def output : Output → Json
  | .ok bs n => Json.arr #[0,toJson (bs.map UInt8.toNat),toJson n]
  | .fuel n text => Json.arr #[1,toJson n,toJson text]
  | .trapped msg text => Json.arr #[2,toJson msg,toJson text]

def event (e : ReadDisclosure.Event) : Json := Json.arr #[toJson e.target,toJson e.level,
  toJson e.message,toJson e.shim,toJson e.resultCode,toJson e.outputBytes]

def recordView (tag : Nat) (v : View) :=
  row [toJson tag,output v.output,toJson (v.events.map event)]

def bytes (s : String) := s.toUTF8.data.toList

def names : List Bytes :=
  [bytes "a/b",bytes "a/./b",bytes "a//b",bytes "a/missing",bytes "a/b" ++ [0],[255]]

def samples : List Bytes :=
  [[],[10],[13],[120,10,121],[120,10,122],[120,10,121,122],[120,13,121],
   [97,44,98,10,120,10],[255,0,44,10],[97,44,98]]

def evidence (r : Request) (xs : Bytes) : Evidence :=
  match r.text with
  | none => .quiet
  | some name =>
    if name = "a/missing" || r.input.contains 0 then .missing name
    else ReadProvider.Controls.readEvidence name (r.allows Sample.obj.path) xs

def modes : List Mode := [.disabled,.filtered,.enabled]

def trials (p : Program) : IO Unit := do
  for (m,k) in modes.zipIdx do
    for roots in ReadProvider.Controls.roots do
      for input in names do
        let r : Request := ⟨input,roots,false⟩
        for xs in samples do
          let f := {files with source := fun _ => xs}
          for b in [0,xs.length,xs.length+1,18446744073709551615] do
            let i : Input := ⟨f,{},r,Cases.basic.arena,b,evidence r xs⟩
            let some out := check p i m | throw (IO.userError "invalid case")
            recordView k out
    let long := {Sample.request with input := List.replicate (pathLimit+1) 97}
    let some largePath := check p ⟨files,{},long,Cases.basic.arena,7,.quiet⟩ m
      | throw (IO.userError "oversized path")
    recordView k largePath
    let xs : Bytes := List.replicate (fileLimit+1) 0
    let f := {files with source := fun _ => xs}
    let e := fixture "a/b" Sample.obj.path handle [.chunk (fileLimit+1) xs]
    let some largeFile := check p ⟨f,{},Sample.request,Cases.basic.arena,7,e⟩ m
      | throw (IO.userError "oversized response")
    recordView k largeFile

def decisions : List Decision := [.pending,.forbid,.allow]

def policyTests (p : Program) : IO Unit := do
  for a in decisions do
    for b in decisions do
      for c in decisions do
        for d in decisions do
          for t in [false,true] do row [3,toJson (compatible p ⟨a,b,c,d⟩ t)]

def filters : IO Unit := do
  for bits in ReadProvider.Controls.words [false,true] 5 do
    let [a,b,c,d,e] := bits | throw (IO.userError "filter")
    let x : Filter := ⟨a,b,c,d,e⟩
    row [4,toJson x.visit,toJson ((x.dispatch denial).map event)]

def failures (p : Program) : IO Unit := do
  for mode in modes do
    for why in [Issue.malformed,.longPath,.unresolved,.forbidden,.io,.tooLarge,.reserve,.copy] do
      recordView 5 (view mode (summarize 0 (.error why)))
    for xs in samples do
      let f := {files with source := fun _ => xs}
      for i in [:xs.length+1] do
        let take := (xs.take i).map fun b => ReadProvider.IO.Progress.chunk 2 [b]
        let es := ReadProvider.IO.schedule handle take ++ ReadProvider.IO.fail handle
        let e := Evidence.resolved "a/b" (absolute Sample.obj.path) (some (.held handle es))
        let some out := check p ⟨f,{},Sample.request,Cases.basic.arena,7,e⟩ mode
          | throw (IO.userError "interrupted")
        recordView 6 out
      for a in [Arena.mk 1 true false true,Arena.mk 1 true true false] do
        let some out := check p ⟨f,{},Sample.request,a,7,evidence Sample.request xs⟩ mode
          | throw (IO.userError "allocation failure")
        recordView 7 out

def mutations (p : Program) : IO Unit := do
  for lists in [false,true] do
    let lines := if lists then p.trace else p.returns
    for (line,i) in lines.zipIdx do
      for k in [:line.length] do
        let edited := lines.set i (line.eraseIdx k)
        let q := if lists then {p with trace := edited} else {p with returns := edited}
        if accepts q || (check q Samples.refused .enabled).isSome then
          throw (IO.userError "omission")
        row [8,toJson lists,toJson i,toJson k]

def controls (p : Program) : IO Unit := do
  unless accepts p do throw (IO.userError "program")
  trials p
  policyTests p
  filters
  failures p
  mutations p

end ReadDisclosure.Controls
