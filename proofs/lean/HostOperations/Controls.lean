import HostOperations.Stream

namespace HostOperations.Controls
open ReadDisclosure.Samples StreamLine.Examples
open ReadDisclosure (Filter Input Policy)
open Lean (toJson)

def clear : Policy := ⟨.allow,.allow,.allow,.allow⟩
def off : Filter := ⟨false,true,true,true,true⟩
def muted : Filter := ⟨true,false,true,true,true⟩
def on : Filter := ⟨true,true,true,true,true⟩

def view (out : Option ReadDisclosure.View) : Lean.Json :=
  match out with
  | none => .null
  | some v => .arr #[ReadDisclosure.Controls.output v.output,
    toJson (v.events.map ReadDisclosure.Controls.event)]

def packet (b : Package) (q : Policy) (x : Filter) (i : Input) := do
  ReadDisclosure.Controls.row [
    view (compareRead b q x i),toJson ((delivered b q x i).map (List.map UInt8.toNat)),
    toJson (verify b q x i .normal .air policy full [13,10])]

def policies : List Policy := [
  {},clear,{clear with resolveBeforeGrant := .pending},{clear with revealSize := .forbid},
  {clear with distinguishDenial := .pending},{clear with logDenial := .forbid}]

def words : Nat → List CsvRead.Bytes
  | 0 => [[]]
  | n+1 => ([10,13,65,255] : CsvRead.Bytes).flatMap fun x => (words n).map (x :: ·)

def sample (b : Package) (xs : CsvRead.Bytes) (q : Nat) : IO Unit := do
  let es := StreamLine.session policy (fun _ => ⟨q,q%2,q/2⟩) (2 * xs.length+4) xs
  let read := (StreamLine.view es).received
  let line := (StreamLine.view es).written
  let i := contents xs
  let run := verify b clear on
  let report := run i .normal .air policy es
  let checks := [
    report line,run i .early .air policy es line,
    run i .normal .wasm policy es line,run i .early .wasm policy es line,
    report (CsvRead.header xs),report (line ++ [10]),report line.dropLast,
    run (contents (xs ++ [66])) .normal .air policy es line,
    run (contents (99::xs)) .normal .air policy es line,
    run i .normal .air policy es.dropLast line,
    run i .normal .air {policy with readGrant := none} es line,
    run i .normal .air {policy with writeGrant := none} es line,
    run {i with budget := xs.length} .normal .air policy es line]
  ReadDisclosure.Controls.row [toJson (xs.map UInt8.toNat),toJson q,
    view (compareRead b clear on i),toJson (read.map UInt8.toNat),
    toJson (line.map UInt8.toNat),toJson checks]

def controls (b : Package) : IO Unit := do
  let ok := contents [13,10,255]
  for trial in [b,{b with joint := {b.joint with declarations := HostEffects.installed}},
      {b with program := {b.program with trace := []}},
      {b with program := {b.program with returns := []}},
      {b with uses := b.uses.dropLast},{b with uses := b.uses ++ [0]}] do
    packet trial clear on ok
  for idx in List.range b.uses.length do
    packet {b with uses := b.uses.set idx 255} clear on ok
  for q in policies do
    for x in [off,muted,on] do
      for i in [ok,ReadDisclosure.Samples.refused,missing,{ok with budget := 3},
          {ok with evidence := .quiet},{ok with config := {ok.config with engine := false}}] do
        packet b q x i
  for xs in (List.range 4).flatMap words ++ [[65,66,67,68,10],[65,66,10,67,68],[0,13,10,255]] do
    for q in [0,3] do sample b xs q

end HostOperations.Controls
