import Expressions.Pair

namespace Expressions

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

namespace Air
open BufferCore (State Event Phase World Heap Regs start put Legal Protected
  invalid assign finish Coupled reduced strip Ty Exit Sections)

namespace Tests

def require (b : Bool) (msg : String) : IO Unit := unless b do throw (IO.userError msg)

def stages (g : Guest) (s : Sections) : IO Nat := do
  let p := reference g
  require (accepts g s && validRanks g) "bad guest"
  require (!matchesStages p {s with a2 := s.a1}) "unmetered"
  let mut count := 0
  for i in [:3] do
    let row := [s.a0,s.a1,s.a2][i]!
    for (x,j) in row.zipIdx do
      let ys := row.set j (x ^^^ 1)
      let fresh := if i = 0 then {s with a0 := ys} else if i = 1 then
        {s with a1 := ys} else {s with a2 := ys}
      require (!accepts g fresh) "altered stage"
      count := count + 1
  return count

def negative (raw : Bytes) (src : Bytes) : IO Nat := do
  let mut typed := 0
  for (b,i) in raw.zipIdx do
    let edit := raw.set i (b ^^^ 1)
    require (!validatesPair src edit) "altered executable accepted"
    if (load edit).isSome then typed := typed+1
    require ((decode (raw.take i)).isNone) "truncated executable"
  require ((decode (raw ++ [0])).isNone) "trailing executable"
  return typed

def trial (p q : Sections) (r : Trial) : IO (Nat × Nat) := do
  require (agreesAt p q r) "witness"
  require (!passes {r with a := r.a-1} && !passes {r with b := r.b-1}) "fee too low"
  require (!passes {r with a := r.a+1} && !passes {r with b := r.b+1}) "inexact fee"
  require (!passes {r with n := r.n-1} && !passes {r with k := r.k-1}) "early completion"
  let src := bytes r.xs
  let raw := compile src
  let text := interpret src
  for (g,fee,n) in [(Guest.interpreter,r.a,r.n),(Guest.compiler,r.b,r.k)] do
    let guest := reference g
    let endState := trace g r.xs fee n
    for b in [0,fee-1,fee,fee+1] do
      let result := trace g r.xs b n
      let before := runAt guest true n (start r.xs b)
      require (before.phase == result.phase && before.world.log == result.world.log &&
        before.world.fuel == result.world.fuel) "metering"
      if b < fee then
        require (result.phase == .refused && (readBack result).isNone &&
          result.world.fuel == 0 &&
          result.world.log == .refused :: strip (fee-b) endState.world.log) "bad refusal"
      else
        require (readBack result == some (spec g r.xs) && result.world.fuel == b-fee)
          "budget mismatch"
  match parse src with
  | none =>
    require (raw == bad && text == bad && (load raw).isNone) "error tag"
    return (0,0)
  | some t =>
    require (readerFee t == r.a && writerFee t == r.b && render t.value == some text)
      "render or fee"
    require (recover raw == some src && invoke raw == some t.value) "wrong module"
    return (raw.length,← negative raw src)

def tests (p q : Sections) : IO Unit := do
  let n ← stages .interpreter p
  let m ← stages .compiler q
  require (!accepts .interpreter q && !accepts .compiler p) "wrong guest"
  IO.println s!"Refused {n+m} individual AIR edits, both swaps and both debit omissions."
  let mut totalBytes := 0
  let mut typed := 0
  for r in casesToCheck do
    let (k,c) ← trial p q r
    totalBytes := totalBytes+k
    typed := typed+c
  IO.println s!"Checked {casesToCheck.length} pairs and {8*casesToCheck.length} AIR budget comparisons."
  IO.println s!"Refused {totalBytes} byte edits, including {typed} still typed, and all strict prefixes."
  for is in [[],[Ins.add],[Ins.minus,.xor],[Ins.imm 3,.imm 5]] do
    let raw := image is
    require (decode raw == some is && (load raw).isNone && (invoke raw).isNone) "stack fault"
  let long := Token.bytes (.lit (BitVec.ofNat 64 (2^63))) ++ List.replicate 4087 1
  let some t := parse long | throw (IO.userError "deep parse")
  let raw := compile long
  require (readerFee t == 77692 && raw.length == 12309 && (code t).length == 8175 &&
    invoke raw == some t.value && (interpret long).length == 21) "maximum"
  require (!validatesPair (long ++ [1]) (compile (long ++ [1]))) "oversize"
  IO.println "Checked stack guards and deepest supported negation chain."

end Tests

end Air

end Expressions
