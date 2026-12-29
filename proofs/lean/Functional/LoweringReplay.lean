import Functional.Pilot.Reject
import Functional.Lowering
open Functional

private def require (test : Bool) (label : String) : IO Unit :=
  unless test do throw (IO.userError label)

private def readProgram (path : System.FilePath) : IO Program := do
  let bytes ← IO.FS.readBinFile path
  let some p := decode bytes | throw (IO.userError s!"rejected {path}")
  require (encode p == bytes.toList) "wire drift"
  return p

private def strings : Nat → List (Array UInt8)
  | 0 => [#[]]
  | n+1 => (strings n).flatMap fun xs => [0,10,13,255].map fun x => xs.push x

private def checkStages (root : System.FilePath) (name : String) : IO Unit := do
  let a0 ← IO.FS.readBinFile (root / s!"{name}.air")
  let a1 ← IO.FS.readBinFile (root / s!"{name}.a1")
  let a2 ← IO.FS.readBinFile (root / s!"{name}.a2")
  let some p := Lowering.validate a0 a1 a2 | throw (IO.userError s!"invalid lowering {name}")
  require (decide (decode a0 = some p)) "wrong subject"
  if name != "line" && name != "advance" then return
  let altered ← IO.FS.readBinFile (root / "omit.air")
  require (Lowering.validate a0 altered a2).isNone "wrong memory lowering"
  -- Keep operation counts consistent even after deleting or doubling a
  -- debit. Each altered record stream has its original control structure.
  let words := unpack a2.data.toList
  let index := words.findIdx (· == 11)
  let before := words.take (index - 6)
  let cond := [4,3,2,1,0]
  let pay := [11,1,0,0,0]
  let branch := [9,3,2,3,0]
  let tail := words.drop (index+10)
  let build := fun ops : List (List Nat) =>
    ((before ++ [ops.length] ++ ops.flatten ++ tail).flatMap little).toByteArray
  require (build [cond,pay,branch] == a2) "unexpected header"
  for edit in [[cond,branch], [pay,cond,branch], [cond,pay,pay,branch],
               [cond,[11,2,0,0,0],branch], [cond,[11,0,0,0,0],branch]] do
    require (Lowering.validate a0 a1 (build edit)).isNone "bad metering accepted"

private def comparePass (p : Program) (s : State) (bound : Nat) (r : Transition) : IO Unit := do
  let result := Lowering.execute (Lowering.lower p) (2*bound) (.aligned (.next s))
  let .aligned t := result | throw (IO.userError "target stranded mid-charge")
  match r, t with
  | .done v _, .done w _ => require (v == w) "lowered result"
  | .failed reason _, .failed why _ => require (reason == why) "lowered fault"
  | _, _ => throw (IO.userError "terminal outcome mismatch")
  let a := r.finalState
  let b := t.finalState
  require (a.memory.bytes == b.memory.bytes && a.fuel == b.fuel && a.trace == b.trace &&
      a.frame.block == b.frame.block && a.frame.pc == b.frame.pc && a.frame.locals == b.frame.locals)
    "lowered state or trace"

private def expect (p : Program) (xs answer : Array UInt8) (budget : Nat) : IO Unit := do
  let bound := 20 * (xs.size + 1)
  let result := run p bound (initial p xs budget)
  comparePass p (initial p xs budget) bound result
  match result with
  | .next _ => throw (IO.userError "interpreter bound")
  | .failed reason _ => throw (IO.userError s!"failed {repr reason}")
  | .done result t =>
    require (output t result == some answer && t.memory.bytes == xs && t.fuel == 0)
      s!"incorrect result or cost for length {xs.size}"
    require ((t.trace.filter (· == .debit)).length == budget) "debit trace"
    let reads := t.trace.reverse.filterMap fun event =>
      match event with
      | .read a b => some (a,b)
      | _ => none
    let expected := if budget == 0 then [] else
      ((xs.toList.take budget).zipIdx.map fun (v,i) => (base+i,v))
    require (reads == expected) "address or value trace"
  if budget > 0 then
    let short := run p bound (initial p xs (budget-1))
    comparePass p (initial p xs (budget-1)) bound short
    match short with
    | .failed .exhausted t =>
      require (t.fuel == 0 && t.memory.bytes == xs) "short budget changed memory"
      require ((t.trace.filter (· == .debit)).length == budget-1) "unpaid debit committed"
    | _ => throw (IO.userError "unfunded run did not refuse")

private def refusals (p : Program) : IO Unit := do
  let raw := encode p
  let words := [1, 2, 0, 0, 1, 1]
  for bad in [[], raw.drop 1, raw ++ [0], raw ++ little 0, raw ++ raw,
              (2 :: raw.drop 1), (List.replicate 43552 0)] do
    require (decode bad.toByteArray).isNone "invalid framing"
  for record in [[7,2,0,0,0], [7,0,1,0,0], [8,1,0,0,0], [11,1,0,0,0],
                 [99,0,0,0,0], [0,0,0,0,0], [9,0,0,0,0]] do
    require (decode ((words ++ record).flatMap little).toByteArray).isNone "invalid instruction"
  let s := initial p #[255] 1
  require (s.memory.read (base-1) == none && s.memory.read base == some 255 &&
           s.memory.read (base+1) == none) "memory boundary"
  match exec s (.ret 2) with
  | .failed .uninitialized _ => pure ()
  | _ => throw (IO.userError "uninitialized read")
  require (flag ((BitVec.ofNat 64 (2^64-1)).slt 0) == 1) "signed comparison"
  require ((BitVec.ofNat 64 (2^64-1)) + 1 == 0) "overflow"

private def negative (root : System.FilePath) (m : Pilot.Mutation) (name : String)
    (acceptedByDecoder : Bool) : IO Unit := do
  let raw ← IO.FS.readBinFile (root / name)
  let p := Pilot.wrongCode m
  require (decide (encode p = raw.data.toList)) s!"negative image drift in {name}"
  require (decide (decode raw = if acceptedByDecoder then some p else none))
    s!"unexpected profile decision for {name}"
  require (!Pilot.checkLine raw) s!"incorrect proof for {name}"
  let failure := Pilot.counterexample p (Pilot.witness m)
  require (decide (failure = some (Pilot.obligation m))) s!"wrong rejection for {name}"
  IO.println s!"Refuted {name} on {repr (Pilot.witness m)} with {repr (Pilot.obligation m)}"

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected fixture directory")
  let root : System.FilePath := dir
  let echo ← readProgram (root / "echo.air")
  let line ← readProgram (root / "line.air")
  let edited ← readProgram (root / "omit.air")
  -- readProgram already checked canonical decoding. Bind the entire program,
  -- including its literal and operand IDs, to the closed kernel theorem.
  require (decide (echo = Pilot.echo)) "echo proof subject mismatch"
  require (decide (line = Pilot.lineCode .normal)) "line proof subject mismatch"
  let alternate ← readProgram (root / "advance.air")
  require (decide (alternate = Pilot.lineCode .early)) "advance proof subject mismatch"
  for name in ["line.air", "advance.air"] do
    require (Pilot.checkLine (← IO.FS.readBinFile (root / name))) s!"missing proof for {name}"
  negative root .omit "omit.air" true
  negative root .empty "empty.air" true
  negative root .stuck "stuck.air" true
  negative root .error "error.rejected" false
  negative root .trap "trap.rejected" false
  for name in ["echo", "line", "advance", "omit", "empty", "stuck"] do
    checkStages root name
  require (line != edited) "operand change lost"
  refusals echo
  let corpus := (List.range 5).flatMap strings
  require (corpus.length == 341) "empty or changed corpus"
  let mut errors := 0
  for xs in corpus ++ [Array.replicate 136 97, Array.replicate 4096 97,
                      (Array.replicate 4095 255).push 10] do
    let i := xs.findIdx (· == 10)
    let answer := xs.extract 0 (i+1)
    let changed := xs.extract 0 i
    expect echo xs xs 0
    expect line xs answer (i+1)
    expect alternate xs answer (i+1)
    expect edited xs changed (i+1)
    if answer != changed && xs.size ≤ 4 then errors := errors+1
  require (errors == 220) "missing counterexamples"
  IO.println "M1 replay passed. 344 inputs per tool, 220 short counterexamples, 1032 short-budget refusals."
  IO.println "Echo A0 matches the checked theorem."
  IO.println "M2 replay passed for two loop proofs and five negative witnesses."
  IO.println "A1 and A2 replay passed for six subjects and 12 invalid lowerings."
