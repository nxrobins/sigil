import CodecWasm.Evidence

namespace CodecWasm
open Codec (Tool)
open Codec.Air

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace Tests
open Codec (Byte)
open Functional.Wasm (Bytes)

def require (ok : Bool) (name : String) : IO Unit :=
  unless ok do throw (IO.userError name)

def tools := [Tool.encode,.streamEncode,.decode,.streamDecode]

def changes (t : Tool) (raw : Bytes) : IO Nat := do
  let mut parsed := 0
  let mut typed := 0
  for (byte,i) in raw.zipIdx do
    let other := raw.set i (byte ^^^ 1)
    match parse other with
    | none => pure ()
    | some m =>
      parsed := parsed+1
      require (binary m == other && decide (m ≠ candidate t)) "stale image"
      if valid m then typed := typed+1
  let b := candidate t
  require (!verify (entry t).meter (layout t) (limit t) {b.main with code := .stop})
    "missing body"
  require (!verify (entry t).meter (layout t).dropLast (limit t) b.main) "dropped hint"
  require (!verify (entry t) (layout t) (limit t) b.main) "no meter"
  require (!verify (entry t).meter (layout t) (limit t-1) b.main) "work bound"
  require (!valid {b with main.code := .op (.call 8) .stop}) "missing argument"
  require (!valid {b with main.code := .op (.br 0) .stop}) "label escaping entry"
  IO.println s!"{raw.length} byte edits refused. {parsed} parsed, {typed} also typed."
  return raw.length

def shortRun (f : Body) : Nat → VM → VM
  | 0,v => v
  | _+1,.halt z w => .halt z w
  | k+1,v => shortRun f k (step f v)

theorem short_exact (f : Body) (n : Nat) (v : VM) : shortRun f n v = walk f n v := by
  induction n generalizing v with
  | zero => rfl
  | succ k ih =>
    cases v with
    | halt => rw [halted]; rfl
    | _ => exact ih _

def check (t : Tool) (raw : Bytes) (xs : Array Byte) : IO Nat := do
  let plan := Codec.Typed.schedule t xs
  for b in [:plan.fee+2] do
    let some (f,v) := launch t raw expected xs b | throw (IO.userError "launch")
    let endState := shortRun f (bound t xs) v
    let .halt z w := endState | throw (IO.userError "no terminal state")
    let other := lastStore t xs b
    require (z == finalResult t xs b && w.log == other.log &&
      w.credit == other.credit && w.bump == other.bump) "execution"
    for i in [0:w.bump+1] do
      require (w.page i == other.page i) "page"
    let bytes := if plan.fee ≤ b then some (t.compute xs.toList) else none
    require (observe endState == bytes) "wrong output or refusal"
  return plan.fee+2

def tests (a b c d : Bytes) : IO Unit := do
  let all := [a,b,c,d]
  let mut count := 0
  let mut edits := 0
  let mut runs := 0
  for (t,raw) in tools.zip all do
    edits := edits + (← changes t raw)
    for (u,image) in tools.zip all do
      let yes := (launch t image expected #[] 0).isSome
      require (yes == (t == u)) "tool selection"
      if yes then count := count+1
    for bad in [{expected with selection := Functional.Wasm.entry},
        {expected with outer := raw}, {expected with custom := []},
        {expected with field := "memory"}, {expected with field := "tool_main"},
        {expected with hosts := expected.hosts.reverse}] do
      require (launch t raw bad #[] 0).isNone "request accepted"
    require (launch t raw expected (Array.replicate (t.limit+1) 0) 0).isNone "oversize"
    let inputs := if t.encoder then ["","f","fo","foo","foob","abcde","abcdef"]
      else ["","A","Zh==","Zg==","Zm9=","Zm8=","Zm9v","Zm9vYg==","AA=A","AA==AA==",
        "!!!!","A!!!","AA!!","AAA!","Zm9v!!!!"]
    let xs := inputs.map (fun s => s.toUTF8.data.map (fun x => Fin.ofNat 256 x.toNat))
    for x in (xs ++ [#[255,0,128,254]]) do
      runs := runs + (← check t raw x)
  IO.println s!"Accepted {count}/16 selections. Refused {edits} byte edits, 24 graph or type controls and 28 requests."
  IO.println s!"Matched {runs} Wasm runs against AIR and the byte contract."

end Tests

end CodecWasm
