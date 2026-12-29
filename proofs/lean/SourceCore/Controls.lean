import SourceCore.Examples

/- These executable controls are separate from the kernel witnesses. -/
namespace SourceCore.Controls
open Functional.Wasm (Subject)

private def require (b : Bool) (reason : String) : IO Unit := do
  unless b do throw (IO.userError reason)

private def rows : List (Subject × Record × Bytes) :=
  [(.echo,record_echo,bundle_echo),(.line .normal,record_line,bundle_line),
    (.line .early,record_advance,bundle_advance)]

private def change (bs : Bytes) : Bytes :=
  match bs with
  | [] => [0]
  | b :: rest => (b ^^^ 1) :: rest

private def records (s : Subject) (r : Record) (held : Bytes) : IO Unit := do
  require (check s r && sameRecord s held r) "positive subject"
  let edit := {r with text := [32,13,10,9] ++ r.text ++ ascii "// ignored"}
  require (check s edit && !sameRecord s held edit) "trivia and exact identity"
  let sourceChanges : List Record :=
    [{r with name := change r.name}, {r with text := 0 :: r.text},
     {r with info := change r.info}, {r with info := []},
     {r with typed := change r.typed}, {r with desugared := change r.desugared},
     {r with typed := change r.typed, desugared := change r.desugared},
     {r with a0 := change r.a0}, {r with a1 := change r.a1}, {r with a2 := change r.a2},
     {r with selection := change r.selection}, {r with inner := change r.inner},
     {r with outer := change r.outer}]
  for bad in sourceChanges do
    require (!check s bad && !sameRecord s held bad) "changed profile"
  for stale in [{r with host := change r.host}, {r with csir := change r.csir},
        {r with info := r.info ++ [0]}] do
    require (check s stale && !sameRecord s held stale) "other record fields"
  require (!sameRecord s (held ++ [0]) r && !sameRecord s held.tail r) "record framing"
  for (t,u,other) in rows do
    if t != s then
      require (!acceptsText t r.text && !check t r && !check s {r with text := u.text} &&
        !sameRecord s other r && !sameRecord t held u) "crossed subject"

private def texts (s : Subject) (r : Record) (held : Bytes) : IO (Nat × Nat) := do
  let pad := 4096 - r.text.length
  let atLimit := r.text ++ List.replicate pad 32
  require (acceptsText s atLimit && !acceptsText s (32 :: atLimit)) "source limit"
  let mut retained := 0
  let mut refused := 0
  for i in [:r.text.length] do
    for bit in [:8] do
      let raw := r.text.set i (r.text[i]! ^^^ ((1 : UInt8) <<< bit.toUInt8))
      let new := {r with text := raw}
      require (!sameRecord s held new) "modified source matched old record"
      if acceptsText s raw then
        require (check s new && lex raw == lex r.text) "different tokens"
        retained := retained+1
      else
        require (!check s new) "unexpected source acceptance"
        refused := refused+1
  return (retained,refused)

private def syntaxTests : IO Unit := do
  let plain := words ["return","p","*","4294967296","+","n",";","}"]
  let header := preamble .scan
  require (parse (header ++ plain) == some ⟨.scan,.ret (TypedCore.Loop.pack .len)⟩)
    "operator precedence"
  for body in [
      ["return","i",";","}"], ["i","+=","1",";","return","n",";","}"],
      ["let","b","=","b",";","return","b",";","}"],
      ["if","p","==","0","{","let","b","=","n",";","}","return","b",";","}"],
      ["let","mut","i","=","0",";","let","mut","i","=","0",";","return","i",";","}"],
      ["let","mut","b","=","0",";","return","b",";","}"],
      ["return","p",";","return","n",";","}"], ["return","p",";","}",";"]] do
    require ((parse (header ++ words body)).isNone) "scope, assignment or return"
  require (decimal (ascii "9223372036854775807") == some 9223372036854775807)
    "largest literal"
  for bad in ["","00","010","0xA","1_0","-1","9223372036854775808","18446744073709551616"] do
    require ((decimal (ascii bad)).isNone) "noncanonical or oversized numeral"
  require (lex (ascii "i+=1// text\rstill hidden\nb==10") ==
    some (words ["i","+=","1","b","==","10"])) "operators and comments"
  for bad in [[0],[47],[47,47,226],[47,47,128],[47,47,226,128,147],[226,128,148]] do
    require ((lex bad).isNone) "unsupported or malformed bytes"

private def results (s : Subject) (r : Record) : IO Nat := do
  let mut count := 0
  for xs in [#[],#[0],#[10],#[13,10,255],#[255,0,13,255],Array.replicate 4096 255,
      (Array.replicate 4095 0).push 10, (#[10] ++ Array.replicate 4095 255)] do
    let cost := Functional.Wasm.need s xs
    for b in [0,cost-1,cost,cost+1,xs.size+1,2^64-1] do
      let n := TypedCore.Loop.ticks s xs
      let some m := runText r.text xs b n | throw (IO.userError "lost text")
      let out := Functional.Wasm.expected s xs b
      require (m.fuel == out.fuel && m.trace == out.trace) "history"
      match m.control with
      | .done v =>
        require (cost ≤ b && Functional.Wasm.unpackResult xs v ==
          some (Functional.Wasm.outputBytes s xs) && m.fuel+cost == b) "incorrect return"
      | .exhausted => require (b < cost && m.fuel == 0) "incorrect refusal"
      | _ => throw (IO.userError "live or faulted")
      count := count + 1
  return count

def run (negative : List Bytes) : IO Unit := do
  syntaxTests
  require (negative.length == 3 && negative.eraseDups.length == 3) "negative inventory"
  let mut same := 0
  let mut bad := 0
  let mut runs := 0
  for (s,r,held) in rows do
    for text in negative do
      require ((elaborate text).isSome && !acceptsText s text && !check s {r with text})
        "incorrect algorithm"
    records s r held
    let (kept,rejected) ← texts s r held
    same := same + kept
    bad := bad + rejected
    runs := runs + (← results s r)
  IO.println s!"Source bits {same} same tokens, {bad} refused, {same+bad} stale records refused"
  IO.println s!"Checked {runs} source executions and 9 crossed negative sources"

end SourceCore.Controls
