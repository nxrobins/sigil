import Functional.Wasm.Admission

/- The route comparison uses a fresh generation 7 with a 64-byte limit.
   Only model inputs are encoded here. The Rust fixture independently
   signs the actual companion and checks the real release. -/
open Functional.Wasm Functional.Wasm.Admission

private def refusal : Admission.Reason → String
  | .assumptions => "assumptions_unmet"
  | .unproved => "unproved"
  | .unsupported => "unsupported"
  | .rejected => "rejected"

private def render : Admission.Decision → String
  | .refused why => refusal why
  | .returned a =>
    let values := a.bytes.toList.map fun x => toString x.toNat
    s!"ok {a.charge} [{String.intercalate "," values}]"

private def probes (d : Deployment.Publication Nat) (route : Route) (text : Option Admission.Bytes) :
    List (String × Sample Nat) := Id.run do
  let c : Admission.Call := ⟨route,text,#[255,10,0],100⟩
  let probe (label : String) (call : Admission.Call) (g : Grants := []) (e : Conditions := {}) :=
    (label,Sample.mk call g e (.frame (some d.held) (some (expectedReply d.frozen call))))
  let wrong := if text.isSome then none else some d.frozen.text
  let mut rows := [
    probe "through" c,
    probe "empty" {c with input := #[]},
    probe "noLF" {c with input := #[0,13,255]},
    probe "limit" {c with input := Array.replicate 64 65},
    probe "excess" {c with input := Array.replicate 65 65},
    probe "huge" {c with input := Array.replicate 4097 65},
    probe "minimum" {c with budget := 4},
    probe "short" {c with budget := 3},
    probe "zero" {c with budget := 0},
    probe "over" {c with budget := 101},
    probe "maximum" {c with budget := 2^64-1},
    probe "presence" {c with supplied := wrong},
    probe "emptySource" {c with supplied := some []},
    probe "newline" {c with supplied := some (d.frozen.text ++ [10])},
    probe "largeSource" {c with supplied := some (List.replicate 65537 97)}]
  for cat in List.finRange 10 do
    rows := rows ++ [probe s!"grant{cat.val}" c [(cat,[1])]]
  let many : Grants := List.replicate 256 (5,[7])
  return rows ++ [
    probe "zeroSeed" c [(6,[0])],
    probe "otherValue" c [(8,[2,3,4])],
    probe "atCap" c many,
    probe "aboveCap" c ((5,[7]) :: many),
    probe "combined" c [(6,[0]),(8,[1,2])],
    probe "alive" c,
    probe "loss" c [(8,[2])] {initialLease := false},
    probe "stillLost" c,
    probe "beforeLease" {c with supplied := wrong},
    probe "afterLease" {c with supplied := some []},
    probe "retired" c [] {reader := false}]

private def faults (d : Deployment.Publication Nat) : IO Unit := do
  let c : Admission.Call := ⟨.forge,none,#[65,10,66],100⟩
  let a := expectedReply d.frozen c
  let frame := Exchange.frame (some d.held) (some a)
  let bad := Exchange.frame (some d.held) (some {a with charge := a.charge + 1})
  let tests : List (Conditions × Exchange Nat × Phase × Admission.Reason) := [
    ({reader := false},frame,.reader,.rejected),
    ({initialLease := false},frame,.lease,.assumptions),
    ({permit := false,subject := some .unproved},frame,.capacity,.assumptions),
    ({encoded := false},frame,.encode,.rejected),
    ({subject := some .unsupported},frame,.subject,.unsupported),
    ({subject := some .unproved},frame,.subject,.unproved),
    ({subject := some .unproved,finalLease := false},frame,.subject,.assumptions),
    ({signature := false},frame,.signature,.rejected),
    ({nonce := false},frame,.nonce,.rejected),
    ({},.deadline,.transport,.assumptions),
    ({},.failed [1,2],.transport,.rejected),
    ({finalLease := false},.failed [1],.transport,.assumptions),
    ({},.frame none (some a),.transport,.rejected),
    ({},.frame (some {d.held with version := 8}) (some a),.transport,.rejected),
    ({},.frame (some {d.held with record := []}) (some a),.transport,.rejected),
    ({},.frame (some {d.held with evidence := 2}) (some a),.transport,.rejected),
    ({},.frame (some {d.held with sections := {d.held.sections with inner := ByteArray.empty}})
        (some a),.transport,.rejected),
    ({recheck := some .unproved},frame,.recheck,.unproved),
    ({signatureAgain := false},frame,.signedAgain,.rejected),
    ({},.frame (some d.held) none,.decode,.rejected),
    ({finalLease := false},frame,.decode,.assumptions),
    ({},.frame (some d.held) (some {a with bytes := #[]}),.comparison,.rejected),
    ({onTime := false},bad,.comparison,.rejected),
    ({onTime := false},frame,.clock,.assumptions)]
  for (e,x,stage,why) in tests do
    unless Admission.run d c [] e x == ⟨stage,.refused why⟩ do
      throw (IO.userError "admission fault priority")
  unless tests.length == 24 do throw (IO.userError "missing fault")

def checkAdmission (name : String) (ct : Catalogue.Contract) (r : Binding.Record)
    (bytes : Admission.Bytes) : IO Unit := do
  let frozen : Review.Frozen := ⟨⟨ct,7,64,100⟩,r.name,r.text,List.replicate 160 0⟩
  let d : Deployment.Publication Nat := ⟨frozen,⟨bytes,r.sections,9,1⟩⟩
  faults d
  IO.println s!"Admission {name} checked 24 faults"
  let routes : List (String × Route × Option Admission.Bytes) :=
    [("forge",.forge,none),("mcp",.mcp,some r.text),
     ("serve",.serve 100,none),("library",.library,some r.text)]
  for (key,route,shown) in routes do
    let samples := probes d route shown
    let (results,live) := series d true (samples.map Prod.snd)
    unless !live && samples.length == 36 && results.length == 36 do
      throw (IO.userError "admission history")
    for (label,_) in samples, result in results do
      IO.println s!"Call {name} {key} {label} {render result.decision}"
